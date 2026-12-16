#!/usr/bin/env python3
"""Author-side FLINT (`fmpz`/`fmpq` C-library) exact arithmetic cross-check of
`branchB_xge3_120_noexcess_ptol_r6b.json` (`D_B^{>=3} = {d in D_B : X_c(d) >= 3 for all c in U_120}`).

Evaluates all 42,210 product/Ptolemy/SOC rows and 191 ordered squares directly over `flint.fmpq`
using dense/sparse `fmpz` outer products and `K`-involution symmetrization, confirming:
  - `uses_excess == False` (zero `F - 24` rows),
  - `U_flint == Fraction(cert['upper']) < 24`,
  - `repair_flint == Fraction(cert['repair'])`,
  - `U_flint >= 237/10` (feasible 1D line metric trap).
"""
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import time

import flint

if not __debug__:
    raise RuntimeError("Run without -O so all assertions execute.")

WORK_DIR = Path(__file__).resolve().parent
CERT_PATH = WORK_DIR / "certificates" / "branchB_xge3_120_noexcess_ptol_r6b.json"
EXPECTED_SHA = "98213d7731d0944ddfdf327d47dbe5b91bb8008746f235cab8b2f0a8990c3705"

V = range(20)
E = set()
for i in range(5):
    j = (i + 1) % 5
    for u, v in [(i, j), (i, 5 + i), (5 + i, 10 + i), (10 + i, 5 + j), (10 + i, 15 + i), (15 + i, 15 + j)]:
        E.add((min(u, v), max(u, v)))

pairs_list = list(combinations(V, 2))
idx = {p: i for i, p in enumerate(pairs_list, 1)}
def d(a, b):
    return idx[(a, b) if a < b else (b, a)]

blocks = [
    {d(i, j) for i, j in r}
    for r in [
        [(0, 1), (3, 8), (7, 11), (9, 14), (10, 15), (17, 18)],
        [(0, 4), (2, 7), (6, 10), (8, 13), (14, 19), (16, 17)],
        [(0, 5), (2, 3), (6, 11), (9, 13), (12, 17), (15, 19)],
        [(1, 2), (4, 9), (5, 10), (8, 12), (11, 16), (18, 19)],
        [(1, 6), (3, 4), (5, 14), (7, 12), (13, 18), (15, 16)],
    ]
]
edges = {idx[p] for p in E}

anti = [17, 18, 19, 15, 16, 12, 13, 14, 10, 11, 8, 9, 5, 6, 7, 3, 4, 0, 1, 2]
g_anti = [0] + [d(anti[i], anti[j]) for i, j in pairs_list]
assert all(g_anti[g_anti[k]] == k for k in range(191))
assert all({g_anti[k] for k in blk} == blk for blk in blocks)

cross_120_set = set()
for mask in range(0, 1 << 20, 2):
    if mask.bit_count() != 10:
        continue
    S_c = [u for u in V if (mask >> u) & 1]
    T_c = [u for u in V if not ((mask >> u) & 1)]
    cp = tuple(sorted(d(u, v) for u in S_c for v in T_c))
    if sum(1 for e_id in cp if e_id in edges) == 24:
        cross_120_set.add(cp)
CROSS_120 = sorted(cross_120_set)
assert len(CROSS_120) == 120


def eval_lin_fmpq(f, x_thr: int):
    k, *a = f
    if k == "unit":
        return {0: flint.fmpq(1)}
    if k == "excess":
        raise AssertionError("excess forbidden!")
    if k == "cap":
        return {0: flint.fmpq(25), **{e_id: flint.fmpq(-1) for e_id in edges}}
    if k == "d":
        return {a[0]: flint.fmpq(1)}
    if k == "box":
        return {0: flint.fmpq(1), a[0]: flint.fmpq(-1)}
    if k == "tri":
        u, v, w = a
        return {d(u, v): flint.fmpq(1), d(v, w): flint.fmpq(1), d(u, w): flint.fmpq(-1)}
    if k == "block":
        return {j: flint.fmpq(1) for j in blocks[a[0]]}
    if k == "room":
        return {0: flint.fmpq(6), **{j: flint.fmpq(-1) for j in blocks[a[0]]}}
    if k == "ord":
        i, j = a
        assert (i, j) in [(0, 1), (1, 2), (2, 3), (2, 4)]
        return {**{u: flint.fmpq(-1) for u in blocks[i]}, **{u: flint.fmpq(1) for u in blocks[j]}}
    if k == "lb_b0":
        p, q = a
        assert (p, q) == (2, 1)
        return {0: flint.fmpq(-p, q), **{j: flint.fmpq(1) for j in blocks[0]}}
    if k == "x_cut120_lb":
        (c_idx,) = a
        return {0: flint.fmpq(100 - x_thr, 100), **{p_i: flint.fmpq(-1, 100) for p_i in CROSS_120[c_idx]}}
    if k == "cop":
        s_w = sum(a)
        m = s_w * s_w
        out = {0: flint.fmpq(1)}
        for (i, j), k_p in idx.items():
            if a[i] and a[j]:
                out[k_p] = flint.fmpq(-4 * a[i] * a[j], m)
        return out
    raise AssertionError(f"Unknown linear tag {f}")


def main():
    t0 = time.monotonic()
    raw = CERT_PATH.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == EXPECTED_SHA, f"SHA mismatch: {sha}"
    c = json.loads(raw)
    sw, sz = c["den"]
    x_thr = c["x_cut120_threshold"]
    assert x_thr == 3 and c["interval"] == [[2, 1], [6, 1]] and c["pt"] is True

    # Upper-triangular polynomial accumulator over flint.fmpq: R[i][j] for 0 <= i <= j <= 190
    R_mat = [[flint.fmpq(0) for _ in range(191)] for _ in range(191)]

    def add_outer_fmpq(dict_a, dict_b, scale_q: flint.fmpq):
        items_b = list(dict_b.items())
        for ia, va in dict_a.items():
            sva = scale_q * va
            for ib, vb in items_b:
                prod = sva * vb
                if ia <= ib:
                    R_mat[ia][ib] += prod
                else:
                    R_mat[ib][ia] += prod

    inv_sz2 = flint.fmpq(1, sz * sz)
    for z in c["ordered_squares"]:
        dz = {k: flint.fmpq(v) for k, v in enumerate(z) if v != 0}
        add_outer_fmpq(dz, dz, inv_sz2)

    inv_sw = flint.fmpq(1, sw)
    n_x120_rows = 0
    for w_int, t in c["triple"]:
        wq = flint.fmpq(w_int) * inv_sw
        if t[0] == "prod":
            _, f1, f2 = t
            if f1[0] == "x_cut120_lb" or f2[0] == "x_cut120_lb":
                n_x120_rows += 1
            add_outer_fmpq(eval_lin_fmpq(f1, x_thr), eval_lin_fmpq(f2, x_thr), wq)
        elif t[0] == "pt":
            _, u, v, x, y = t
            add_outer_fmpq({d(u, x): flint.fmpq(1)}, {d(v, y): flint.fmpq(1)}, wq)
            add_outer_fmpq({d(u, y): flint.fmpq(1)}, {d(v, x): flint.fmpq(1)}, wq)
            add_outer_fmpq({d(u, v): flint.fmpq(1)}, {d(x, y): flint.fmpq(1)}, -wq)
        elif t[0] == "soc":
            _, u, v, x, y = t
            buv = {0: flint.fmpq(1)} if u == v else {0: flint.fmpq(1), d(u, v): flint.fmpq(-1)}
            bxy = {0: flint.fmpq(1)} if x == y else {0: flint.fmpq(1), d(x, y): flint.fmpq(-1)}
            add_outer_fmpq(buv, bxy, wq)
            r_dict = {0: flint.fmpq(-2)}
            for ia in (u, v):
                for ib in (x, y):
                    if ia != ib:
                        kp = d(ia, ib)
                        r_dict[kp] = r_dict.get(kp, flint.fmpq(0)) + flint.fmpq(1)
            add_outer_fmpq(r_dict, r_dict, -wq * flint.fmpq(1, 4))
        else:
            raise AssertionError(f"Unexpected recipe {t}")

    # Symmetrize over K = {id, g_anti} and add F(d)
    half = flint.fmpq(1, 2)
    R_sym = [[flint.fmpq(0) for _ in range(191)] for _ in range(191)]
    for i in range(191):
        gi = g_anti[i]
        for j in range(i, 191):
            val = R_mat[i][j]
            if val == 0:
                continue
            hval = val * half
            R_sym[i][j] += hval
            gj = g_anti[j]
            a, b = (gi, gj) if gi <= gj else (gj, gi)
            R_sym[a][b] += hval

    for e_id in edges:
        R_sym[0][e_id] += flint.fmpq(1)

    cost_q = flint.fmpq(0)
    zero_q = flint.fmpq(0)
    for i in range(191):
        for j in range(i, 191):
            if i == 0 and j == 0:
                continue
            if R_sym[i][j] > zero_q:
                cost_q += R_sym[i][j]

    U_q = R_sym[0][0] + cost_q
    U_frac = Fraction(int(U_q.p), int(U_q.q))
    rep_frac = Fraction(int(cost_q.p), int(cost_q.q))
    assert U_frac == Fraction(c["upper"]), "FLINT vs certificate upper mismatch!"
    assert rep_frac == Fraction(c["repair"]), "FLINT vs certificate repair mismatch!"
    assert Fraction(237, 10) <= U_frac < Fraction(24), f"Out of range: {U_frac}"

    dt = time.monotonic() - t0
    print(
        f"FLINT EXACT CROSS-CHECK PASS ({dt:.2f}s): SHA={sha[:16]}..., rows={len(c['triple'])} "
        f"(x_cut120_lb rows={n_x120_rows}), U_flint = {float(U_frac):.15f} < 24 (margin = {float(Fraction(24) - U_frac):.6e})!"
    )


if __name__ == "__main__":
    main()
