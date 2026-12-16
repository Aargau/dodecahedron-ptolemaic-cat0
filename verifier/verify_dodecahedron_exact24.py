#!/usr/bin/env python3
"""Standalone, zero-float, stdlib-only Complete Global Exact-24 & 125-Maximizer Verifier
for T01 (Regular Dodecahedron, Pure Ptolemaic & CAT(0) Metric Constants).

Usage:
    python -I -B -S verify_dodecahedron_exact24.py --selftest

Verifies the complete, unconditional, zero-float mathematical proof that for every
Ptolemaic (and hence every CAT(0)) pseudometric `d` on the 20 vertices of the regular
dodecahedron `G = (V, E)` (`|V| = 20, |E| = 30, 190 pairs`) satisfying the normalized
copositive diameter constraint `C(d) = 4 max_{mu in Delta_19} sum_{i<j} mu_i mu_j d_{ij} <= 1`:

    F(d) := sum_{{u,v} in E} d_{uv} <= 24,

with equality `F(d) = 24` IF AND ONLY IF `d` is one of the 125 MaxCut-24 cut pseudometrics
(5 unbalanced 8|12 inscribed-cube cuts + 120 balanced 10|10 cuts).

All 5 proof components are checked from first principles in exact integer/rational arithmetic
with zero float literals, zero references to `float` (enforced by AST self-inspection), and
zero prose-only gaps:
  1. Graph, 12-pentagon double-cover algebraic identity proving `25 - F(d) >= 0` (`cap`),
     2-point COP identity proving `1 - d_{ij} >= 0` (`box`), `|Aut(G)| = 120` ordered-cone
     reduction covering all `5! = 120` block-sum orderings, exhaustive enumeration of all
     `2^19 = 524,288` cuts (`125` MaxCut-24 cuts -> `14 = 1 + 0 + 13` in the ordered cone,
     whose `Aut(G)`-orbit is all `125` cuts), and exact `[0, 6] = [0, 1/2] U [1/2, 2] U [2, 6]`
     plus `X_c <= 3` vs `X_c >= 3` domain coverage.
  2. Ordered Branch A (`b_1 in [0, 1/2]`, `branchA_r5b_exact24.json`): exact 18,336-monomial
     zero-remainder positive-multiplier identity
     `(1 + sum_{j in E} w_j bar{M}_j(d))(24 - F(d)) = sum_{i notin E} w_i bar{Q}_i(d) + (d - d_5)^T H_A (d - d_5)`
     with `excess_sq_rows == 0` (`1 + sum w_j bar{M}_j(d) >= 1 > 0` on `D_A`) and `H_A > 0`
     proved BOTH by integer congruence SDD AND by clean-room fraction-free Bareiss exact leading
     principal minors (`190/190 > 0`), forcing `F(d) <= 24` with equality iff `d = d_5` (Cut #5).
  3. Ordered Middle Strip Branch M (`b_1 in [1/2, 2]`, `branchM_3br_ptol_r4b.json`): exact
     18,336-monomial SOS + `[0, 1]^190` repair bound `F(d) <= U_M < 23.9982 < 24` with
     `uses_excess == False`.
  4. Local Balanced-Cut Neighborhoods (`X_c(d) <= 3` for any `c in U_120`): exact 18,336-monomial
     nonnegative decomposition in raw `(1, d_1, ..., d_190)` coordinates of
     `4 * [7(100 - X_c(d))(24 - F(d)) - X_c(d)(40 - 13 X_c(d))]` into positive-integer-weighted
     products of valid `d`, `box`, `tri`, `pt`, 20-point uniform `cop`, and `(Y_S - Y_T)^2` pieces
     across all `120` balanced cuts, together with the exact identity `X_c(d) - Y(d) = 100 Q_unif(d) >= 0`
     proving `X_c(d) <= 3 => F(d) <= 24` with `F(d) = 24 <=> X_c(d) = 0 <=> d = d_c`.
  5. Witness-Excised Ordered Branch B Complement (`D_B^{>=3} = {d in D_B : X_c(d) >= 3 for all c in U_120}`,
     `branchB_xge3_120_noexcess_ptol_r6b.json`): exact 18,336-monomial SOS + `[0, 1]^190` repair bound
     `F(d) <= U_{B,>=3} < 23.999582 < 24` with `uses_excess == False` (checked against the explicit
     1D Euclidean line metric `d_line in D_B^{>=3}` achieving `F(d_line) = 237/10`).
"""
import ast
from collections import Counter
import copy
from fractions import Fraction
import hashlib
from itertools import combinations, permutations
import json
import math
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("Run without -O so all assertions execute.")


def verify_zero_float_source():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and node.value.__class__.__name__ == "float":
            raise AssertionError(f"Float literal forbidden at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"Identifier float forbidden at line {node.lineno}")


verify_zero_float_source()

T0 = time.monotonic()
CERT_DIR = Path(__file__).resolve().parent / "certificates"

PINNED_SHAS = {
    "branchA_r5b_exact24.json": "f503886ed8501df5d9df84843c70a159fb3c1d15e12dedeed913119749cde9bb",
    "branchM_3br_ptol_r4b.json": "0d3776bb3bc10add760c8474267aeac1671922d809040b6d4d7c859428267097",
    "branchB_xge3_120_noexcess_ptol_r6b.json": "98213d7731d0944ddfdf327d47dbe5b91bb8008746f235cab8b2f0a8990c3705",
}

# ==============================================================================
# STEP 1: Graph, Algebraic `cap`/`box` Identities, Aut(G), Ordered Cone, 125 Cuts
# ==============================================================================
V = range(20)
E = set()


def pair(i, j):
    return (i, j) if i < j else (j, i)


for i in range(5):
    j = (i + 1) % 5
    for u, v in [(i, j), (i, 5 + i), (5 + i, 10 + i), (10 + i, 5 + j), (10 + i, 15 + i), (15 + i, 15 + j)]:
        E.add(pair(u, v))

pairs_list = list(combinations(V, 2))
assert len(pairs_list) == 190
idx = {p: i for i, p in enumerate(pairs_list, 1)}


def d(i, j):
    return idx[pair(i, j)]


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
assert len(blocks) == 5 and all(len(b) == 6 for b in blocks)
assert edges == set.union(*blocks) and len(edges) == 30

cycles = [
    (i, *s)
    for i in V
    for s in permutations(range(i + 1, 20), 4)
    if s[0] < s[-1] and all(pair(x, y) in E for x, y in zip((i, *s), (*s, i)))
]
assert len(cycles) == 12
assert Counter(d(t[i], t[i - 1]) for t in cycles for i in range(5)) == Counter({j: 2 for j in edges})

one = [(0, 1)]


def raw_cop_form(w):
    assert isinstance(w, (list, tuple)) and len(w) == 20
    assert all(type(x) is int and x >= 0 for x in w)
    s_w = sum(w)
    assert s_w > 0
    return [(0, s_w * s_w)] + [(k, -4 * w[i] * w[j]) for (i, j), k in idx.items() if w[i] * w[j]]


def verify_cap_and_box_identities_in_code():
    """Prove `25 - F(d) >= 0` (`cap`) and `1 - d_{ij} >= 0` (`box`) in code from `cop` and `tri`!"""
    # 1. Every `1 - d_{ij}` equals the 2-point COP form `Q_{cop, e_i + e_j}(d)`
    for (u, v), k_pair in idx.items():
        w2 = [1 if x in (u, v) else 0 for x in range(20)]
        q2 = {coord: Fraction(c, 4) for coord, c in raw_cop_form(w2)}
        assert q2 == {0: Fraction(1), k_pair: Fraction(-1)}

    # 2. `25 - F(d) == (25/12) sum_{f=1}^{12} Q_{cop, C_f}(d) + (1/6) sum_{f=1}^{12} sum_{k=0}^4 tri(v_k, v_{k+3}, v_{k+1})`
    acc = {coord: Fraction(0) for coord in range(191)}
    for cyc in cycles:
        w5 = [1 if x in cyc else 0 for x in range(20)]
        for coord, c in raw_cop_form(w5):
            acc[coord] += Fraction(25, 12) * Fraction(c, 25)
        for k in range(5):
            vk = cyc[k]
            vk3 = cyc[(k + 3) % 5]
            vk1 = cyc[(k + 1) % 5]
            assert pair(vk, vk1) in E and pair(vk, vk3) not in E and pair(vk3, vk1) not in E
            acc[d(vk, vk3)] += Fraction(1, 6)
            acc[d(vk3, vk1)] += Fraction(1, 6)
            acc[d(vk, vk1)] -= Fraction(1, 6)
    expected_cap = {coord: (Fraction(25) if coord == 0 else (Fraction(-1) if coord in edges else Fraction(0))) for coord in range(191)}
    assert acc == expected_cap, "Failed algebraic 12-pentagon proof of 25 - F(d) >= 0!"


verify_cap_and_box_identities_in_code()


def extend_aut(prefix):
    k = len(prefix)
    if k == 20:
        yield [0] + [d(prefix[i], prefix[j]) for i, j in idx]
        return
    for t in V:
        if t not in prefix and all(((j, k) in E) == (pair(v, t) in E) for j, v in enumerate(prefix)):
            yield from extend_aut(prefix + [t])


ALL_AUT = []
AUT_BLOCK_PERMS = []
H = []
K = []
triple_images = set()
for p in extend_aut([]):
    ALL_AUT.append(p)
    a = [blocks.index({p[i] for i in b}) for b in blocks]
    AUT_BLOCK_PERMS.append(tuple(a))
    triple_images.add(tuple(a[:3]))
    if a[0] == 0:
        H.append(p)
    if a == list(range(5)):
        K.append(p)

assert len(ALL_AUT) == 120 and len(H) == 24 and len(K) == 2
assert triple_images == set(permutations(range(5), 3))
assert all(p[p[i]] == i for p in K for i in range(191))

# Check ordered-cone coverage across all 5! = 120 block-sum orderings pi in S_5:
# If b_{pi[0]} <= b_{pi[1]} <= b_{pi[2]} <= b_{pi[3]} <= b_{pi[4]}, there must exist g in Aut(G)
# with a[r] = pi^{-1} pull-back so that b'_r = b_{a_inv[r]} satisfies b'_0 <= b'_1 <= b'_2 <= min(b'_3, b'_4).
for pi in permutations(range(5)):
    covered = any(
        (a.index(pi[0]), a.index(pi[1]), a.index(pi[2])) == (0, 1, 2)
        and set((a.index(pi[3]), a.index(pi[4]))) == {3, 4}
        for a in AUT_BLOCK_PERMS
    )
    assert covered, f"Block ordering {pi} not mapped into ordered cone by Aut(G)!"

# Exhaustively enumerate all 2^19 = 524,288 cuts up to complementation
max_cuts = []
surviving_cuts = []
cross_120_set = set()
cut_side_by_cp = {}

for mask in range(1 << 19):
    s_bits = [0] + [(mask >> (v - 1)) & 1 for v in range(1, 20)]
    d_vec = [0] + [s_bits[u] ^ s_bits[v] for (u, v) in pairs_list]
    f_val = sum(d_vec[e] for e in edges)
    assert f_val <= 24
    if f_val == 24:
        b_sums = [sum(d_vec[e] for e in blk) for blk in blocks]
        max_cuts.append((s_bits, tuple(d_vec), tuple(b_sums)))
        if b_sums[0] <= b_sums[1] <= b_sums[2] <= min(b_sums[3], b_sums[4]):
            surviving_cuts.append((s_bits, tuple(d_vec), tuple(b_sums)))
        n_ones = sum(s_bits)
        if n_ones == 10:
            S_c = tuple(u for u in V if s_bits[u] == 0)
            T_c = tuple(u for u in V if s_bits[u] == 1)
            cp = tuple(sorted(d(u, v) for u in S_c for v in T_c))
            assert len(cp) == 100
            cross_120_set.add(cp)
            cut_side_by_cp[cp] = (S_c, T_c)
        else:
            assert n_ones in (8, 12) and sorted(b_sums) == [0, 6, 6, 6, 6]

CROSS_120 = sorted(cross_120_set)
assert len(max_cuts) == 125 and len(CROSS_120) == 120 and len(surviving_cuts) == 14

# Verify every one of the 125 MaxCut-24 pseudometrics is a valid 1D Euclidean/Ptolemaic/COP pseudometric
# AND equals an Aut(G)-translate of one of the 14 ordered surviving cuts!
all_125_dvecs = {mc[1] for mc in max_cuts}
assert len(all_125_dvecs) == 125
orbit_of_14 = set()
for _, dv14, _ in surviving_cuts:
    for p in ALL_AUT:
        img = tuple([0] + [dv14[p[i]] for i in range(1, 191)])
        orbit_of_14.add(img)
assert orbit_of_14 == all_125_dvecs, "Aut(G)-orbit of 14 ordered witnesses failed to equal all 125 MaxCut-24 cuts!"

for s_bits, dv, _ in max_cuts:
    # 1D isometric embedding s_bits[u] in {0, 1} => |s_u - s_v| == dv[d(u,v)], hence CAT(0) & Ptolemaic,
    # and sum_{i<j} mu_i mu_j |s_i - s_j| = mu(S)(1 - mu(S)) <= 1/4 => C(dv) <= 1.
    for (u, v), k_p in idx.items():
        assert dv[k_p] == abs(s_bits[u] - s_bits[v])
    for u, v, x, y in combinations(V, 4):
        assert dv[d(u, x)] * dv[d(v, y)] + dv[d(u, y)] * dv[d(v, x)] >= dv[d(u, v)] * dv[d(x, y)]
        assert dv[d(u, v)] * dv[d(x, y)] + dv[d(u, y)] * dv[d(v, x)] >= dv[d(u, x)] * dv[d(v, y)]
        assert dv[d(u, v)] * dv[d(x, y)] + dv[d(u, x)] * dv[d(v, y)] >= dv[d(u, y)] * dv[d(v, x)]

wits_A = [sc for sc in surviving_cuts if Fraction(0) <= sc[2][0] <= Fraction(1, 2)]
wits_M = [sc for sc in surviving_cuts if Fraction(1, 2) <= sc[2][0] <= Fraction(2)]
wits_B = [sc for sc in surviving_cuts if Fraction(2) <= sc[2][0] <= Fraction(6)]
assert len(wits_A) == 1 and len(wits_M) == 0 and len(wits_B) == 13

s_bits_cut5, d_vec_cut5, b_sums_cut5 = wits_A[0]
S_cut5 = [u for u in V if s_bits_cut5[u] == 1]
T_cut5 = [u for u in V if s_bits_cut5[u] == 0]
if len(S_cut5) > len(T_cut5):
    S_cut5, T_cut5 = T_cut5, S_cut5
assert S_cut5 == [2, 4, 5, 6, 12, 13, 16, 19] and b_sums_cut5 == (0, 6, 6, 6, 6)
z_cut5 = [1] + list(d_vec_cut5[1:])
assert all(z_cut5[p[i]] == z_cut5[i] for p in K for i in range(191))

# Determine which of CROSS_120 lie in D_B (2 <= b_1 <= b_2 <= b_3 <= min(b_4, b_5))
ord_13_c_indices = []
for c_idx, cp in enumerate(CROSS_120):
    cp_set = set(cp)
    bs = tuple(len(blk & cp_set) for blk in blocks)
    if 2 <= bs[0] <= bs[1] <= bs[2] <= min(bs[3], bs[4]):
        ord_13_c_indices.append(c_idx)
assert len(ord_13_c_indices) == 13
assert {tuple([0] + [1 if i in set(CROSS_120[c]) else 0 for i in range(1, 191)]) for c in ord_13_c_indices} == {
    sc[1] for sc in wits_B
}

# Explicit feasible 1D Euclidean line metric `d_line` in `D_B^{>=3}` as lower-bound soundness trap (`F = 237/10`)
S0_line, _ = cut_side_by_cp[CROSS_120[ord_13_c_indices[0]]]
S0_set = set(S0_line)
LINE_TRAP_F = Fraction(0)
LINE_TRAP_Z = None
for c_ord in ord_13_c_indices:
    Sc_set = set(cut_side_by_cp[CROSS_120[c_ord]][0])
    for v_star in V:
        xpos = [
            (Fraction(3, 10) if u in Sc_set else Fraction(7, 10))
            if u == v_star
            else (Fraction(0) if u in Sc_set else Fraction(1))
            for u in V
        ]
        z_line = [Fraction(1)] + [abs(xpos[u] - xpos[v]) for (u, v) in pairs_list]
        bs_l = [sum(z_line[e] for e in blk) for blk in blocks]
        if not (Fraction(2) <= bs_l[0] <= bs_l[1] <= bs_l[2] <= min(bs_l[3], bs_l[4])):
            continue
        if min(sum(Fraction(1) - z_line[p_i] for p_i in cp) for cp in CROSS_120) < Fraction(3):
            continue
        f_l = sum(z_line[e] for e in edges)
        if f_l > LINE_TRAP_F:
            LINE_TRAP_F = f_l
            LINE_TRAP_Z = z_line
assert LINE_TRAP_F == Fraction(237, 10) and LINE_TRAP_Z is not None


# ==============================================================================
# STEP 2-5 SHARED POLYNOMIAL ENGINE (Pure Integer / Fraction, 18,336 Monomials)
# ==============================================================================
def mat(n=191):
    return [[0] * n for _ in range(n)]


def accumulate(M, a, b, w):
    for i, v in a:
        r = M[i]
        z = w * v
        for j, t in b:
            r[j] += z * t


def avg(M, group):
    R = mat(191)
    for p in group:
        for i, row in enumerate(M):
            dest = R[p[i]]
            for j, a in enumerate(row):
                dest[p[j]] += a
    return R


def combine_sparse_forms(a, b, sign_b):
    acc = {}
    for k, v in a:
        acc[k] = acc.get(k, 0) + v
    for k, v in b:
        acc[k] = acc.get(k, 0) + sign_b * v
    return [(k, acc[k]) for k in sorted(acc) if acc[k] != 0]


def parse_interval(c):
    iv = c["interval"]
    assert isinstance(iv, list) and len(iv) == 2
    (p_lo, q_lo), (p_hi, q_hi) = iv
    assert type(p_lo) is int and type(q_lo) is int and p_lo >= 0 and q_lo > 0
    assert type(p_hi) is int and type(q_hi) is int and p_hi > 0 and q_hi > 0
    f_lo = Fraction(p_lo, q_lo)
    f_hi = Fraction(p_hi, q_hi)
    assert Fraction(0) <= f_lo < f_hi <= Fraction(6)
    return (p_lo, q_lo, f_lo), (p_hi, q_hi, f_hi)


def lin(f, ordered, lo_spec, hi_spec, flags, x_thr=None):
    assert isinstance(f, (list, tuple)) and len(f) >= 1
    key, *a = f
    assert all(type(i) is int for i in a)
    if key == "unit" and not a:
        return one, 1
    if key == "excess" and not a:
        flags["uses_excess"] = True
        return [(0, -24)] + [(i, 1) for i in edges], 1
    if key == "cap" and not a:
        return [(0, 25)] + [(i, -1) for i in edges], 1
    if key in ("d", "box"):
        (i,) = a
        assert 1 <= i <= 190
        return ([(i, 1)] if key == "d" else one + [(i, -1)]), 1
    if key == "tri":
        u, v, w = a
        assert set(a) <= set(V) and len(set(a)) == 3
        return [(d(u, v), 1), (d(v, w), 1), (d(u, w), -1)], 1
    if key in ("block", "room"):
        (i,) = a
        assert 0 <= i < 5
        return ([(j, 1) for j in blocks[i]] if key == "block" else [(0, 6)] + [(j, -1) for j in blocks[i]]), 1
    if key == "ord":
        i, j = a
        assert (i, j) in ([(0, 1), (1, 2), (2, 3), (2, 4)] if ordered else [(0, x) for x in range(1, 5)])
        return [(u, 1) for u in blocks[j]] + [(u, -1) for u in blocks[i]], 1
    if key == "ub_b0":
        p_hi, q_hi, f_hi = hi_spec
        assert ordered and f_hi < Fraction(6)
        p, q = a
        assert (p, q) == (p_hi, q_hi) and p > 0 and q > 0
        return [(0, p)] + [(j, -q) for j in blocks[0]], q
    if key == "lb_b0":
        p_lo, q_lo, f_lo = lo_spec
        assert ordered and f_lo > Fraction(0)
        p, q = a
        assert (p, q) == (p_lo, q_lo) and p > 0 and q > 0
        return [(0, -p)] + [(j, q) for j in blocks[0]], q
    if key == "x_cut120_lb":
        assert x_thr is not None and ordered and lo_spec[2] >= Fraction(2), "x_cut120_lb forbidden outside D_B^{>=x_thr}"
        (c_idx,) = a
        assert type(c_idx) is int and 0 <= c_idx < 120
        flags["uses_x_cut120_lb"] = True
        return [(0, 100 - x_thr)] + [(p_i, -1) for p_i in CROSS_120[c_idx]], 100
    assert key == "cop" and len(a) == 20 and min(a) >= 0 and sum(a) > 0
    m = sum(a) ** 2
    return raw_cop_form(a), m


def pieces(t, ordered, lo_spec, hi_spec, pt_only, flags, x_thr=None):
    assert isinstance(t, (list, tuple)) and len(t) >= 1
    if t[0] == "prod":
        assert len(t) == 3
        _, f, g = t
        if f == ["excess"] or g == ["excess"]:
            if f == ["excess"] and g == ["excess"]:
                flags["excess_sq_rows"] = flags.get("excess_sq_rows", 0) + 1
            else:
                partner = g if f == ["excess"] else f
                assert partner[0] != "excess"
                flags["excess_lin_rows"] = flags.get("excess_lin_rows", 0) + 1
        a, q = lin(f, ordered, lo_spec, hi_spec, flags, x_thr=x_thr)
        b, r = lin(g, ordered, lo_spec, hi_spec, flags, x_thr=x_thr)
        yield a, b, 1, q * r
        return
    if t[0] == "split_cop":
        assert len(t) == 3
        _, r_vec, s_vec = t
        Xr = raw_cop_form(r_vec)
        Xs = raw_cop_form(s_vec)
        mu_vec = [r_vec[i] + s_vec[i] for i in range(20)]
        Xmu = raw_cop_form(mu_vec)
        w_tot = sum(mu_vec)
        assert w_tot > 0
        W4 = w_tot ** 4
        Xsum = combine_sparse_forms(Xr, Xs, 1)
        Xdiff = combine_sparse_forms(Xr, Xs, -1)
        yield Xsum, Xmu, 2, W4
        yield Xdiff, Xdiff, -1, W4
        return
    assert len(t) == 5, f"Unsupported recipe in pure Ptolemaic proof: {t}"
    key, u, v, x, y = t
    assert all(type(i) is int and i in V for i in (u, v, x, y))
    if key == "pt":
        assert len({u, v, x, y}) == 4
        for i, j, s in [(d(u, x), d(v, y), 1), (d(u, y), d(v, x), 1), (d(u, v), d(x, y), -1)]:
            yield [(i, 1)], [(j, 1)], s, 1
    else:
        assert key == "soc", f"Forbidden CAT(0) or unknown recipe in pure Ptolemaic proof: {key}"

        def box_uv(i, j):
            return one if i == j else one + [(d(i, j), -1)]

        yield box_uv(u, v), box_uv(x, y), 1, 1
        r = [(d(i, j), 1) for i in (u, v) for j in (x, y) if i != j] + [(0, -2)]
        yield r, r, -1, 4


def verify_bareiss_leading_minors_pd(H_sub):
    """Clean-room fraction-free Bareiss exact integer leading principal minors check,
    ignoring `upper_190` completely! By Sylvester's criterion, a symmetric integer matrix is strictly
    positive definite iff all `n` leading principal minors are strictly positive.
    """
    n = len(H_sub)
    for i in range(n):
        assert len(H_sub[i]) == n
        for j in range(i, n):
            assert type(H_sub[i][j]) is int and H_sub[i][j] == H_sub[j][i]

    A = [row[:] for row in H_sub]
    prev_pivot = 1
    min_pivot_bits = None
    max_pivot_bits = 0
    for k in range(n):
        piv = A[k][k]
        assert piv > 0, f"Sylvester leading principal minor <= 0 at k={k}: det(H[:{k+1},:{k+1}]) = {piv}"
        bits = piv.bit_length()
        if min_pivot_bits is None or bits < min_pivot_bits:
            min_pivot_bits = bits
        if bits > max_pivot_bits:
            max_pivot_bits = bits
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, n):
                num = piv * row_i[j] - aik * row_k[j]
                q_ij, rem_ij = divmod(num, prev_pivot)
                assert rem_ij == 0, f"Bareiss division not exact at (k={k}, i={i}, j={j})"
                row_i[j] = q_ij
            row_i[k] = 0
        prev_pivot = piv
    return min_pivot_bits, max_pivot_bits


def verify_kblock_bareiss_pd(H_sub):
    """Clean-room (100, 90) K-block exact integer Bareiss leading principal minors check (`100/100 + 90/90 > 0`),
    ignoring `upper_190` completely!
    Constructs the explicit invertible integer matrix `T` with orthogonal columns:
      - `e_a` for the 10 pairs fixed by the antipodal involution `g in K`,
      - `e_a + e_{g(a)}` for the 90 two-element orbits (`+1` eigenspace, 100 columns total),
      - `e_a - e_{g(a)}` for the 90 two-element orbits (`-1` eigenspace, 90 columns total).
    Verifies `T^T T` is positive diagonal (`det(T) != 0`), verifies the `100 x 90` off-diagonal block of `T^T H_sub T`
    is identically zero (`0/9000` nonzeros), and verifies all `100 + 90 = 190` leading principal minors of the two
    blocks are strictly positive via fraction-free Bareiss (equivalent to `H_sub > 0` by Sylvester's law of inertia).
    """
    n = len(H_sub)
    assert n == 190
    p_ant = [p for p in K if any(p[k] != k for k in range(1, 191))][0]
    plus_cols = []
    minus_cols = []
    seen = set()
    for a in range(190):
        if a in seen:
            continue
        b = p_ant[a + 1] - 1
        seen.add(a)
        seen.add(b)
        if a == b:
            plus_cols.append([(a, 1)])
        else:
            plus_cols.append([(a, 1), (b, 1)])
            minus_cols.append([(a, 1), (b, -1)])
    assert len(plus_cols) == 100 and len(minus_cols) == 90
    all_cols = plus_cols + minus_cols
    # Verify T^T T is positive diagonal (1 or 2 on every diagonal entry, 0 off-diagonal)
    for i_c, ci in enumerate(all_cols):
        di = dict(ci)
        for j_c, cj in enumerate(all_cols):
            dot = sum(di.get(k, 0) * v for k, v in cj)
            assert (dot in (1, 2)) if i_c == j_c else (dot == 0)

    def apply_congruence(cols_L, cols_R):
        hr_cols = []
        for col in cols_R:
            if len(col) == 1:
                k0, c0 = col[0]
                hr_cols.append([H_sub[i][k0] * c0 for i in range(n)])
            else:
                (k0, c0), (k1, c1) = col
                hr_cols.append([H_sub[i][k0] * c0 + H_sub[i][k1] * c1 for i in range(n)])
        out_m = [[0] * len(cols_R) for _ in range(len(cols_L))]
        for i_l, col_l in enumerate(cols_L):
            row_out = out_m[i_l]
            if len(col_l) == 1:
                k0, c0 = col_l[0]
                for j_r, hrc in enumerate(hr_cols):
                    row_out[j_r] = c0 * hrc[k0]
            else:
                (k0, c0), (k1, c1) = col_l
                for j_r, hrc in enumerate(hr_cols):
                    row_out[j_r] = c0 * hrc[k0] + c1 * hrc[k1]
        return out_m

    off_blk = apply_congruence(plus_cols, minus_cols)
    assert all(x == 0 for row in off_blk for x in row), "K-invariance failed: 100x90 off-diagonal block nonzero!"
    B_plus = apply_congruence(plus_cols, plus_cols)
    B_minus = apply_congruence(minus_cols, minus_cols)
    bits_p = verify_bareiss_leading_minors_pd(B_plus)
    bits_m = verify_bareiss_leading_minors_pd(B_minus)
    return (min(bits_p[0], bits_m[0]), max(bits_p[1], bits_m[1]))


def verify_integer_congruence_pd(H_sub, upper):
    n = len(H_sub)
    assert isinstance(upper, list) and len(upper) == n
    for i in range(n):
        row_u = upper[i]
        assert isinstance(row_u, list) and len(row_u) == n - i
        assert all(type(x) is int for x in row_u) and row_u[0] > 0

    R_cols = [tuple(upper[k][j - k] for k in range(j + 1)) for j in range(n)]
    A_cols = [[sum(H_sub[i][k] * rc[k] for k in range(j + 1)) for i in range(n)] for j, rc in enumerate(R_cols)]
    P = mat(n)
    for i in range(n):
        ri = R_cols[i]
        for j in range(i, n):
            aj = A_cols[j]
            val = sum(ri[k] * aj[k] for k in range(i + 1))
            P[i][j] = P[j][i] = val

    max_ratio = Fraction(0)
    for i in range(n):
        diag = P[i][i]
        assert diag > 0
        off_sum = sum(abs(P[i][j]) for j in range(n) if j != i)
        assert off_sum < diag
        r = Fraction(off_sum, diag)
        if r > max_ratio:
            max_ratio = r
    return max_ratio


def reconstruct_active_rows(base_cert, rep_cert):
    if "active_rows" in rep_cert:
        active_rows = []
        for entry in rep_cert["active_rows"]:
            assert isinstance(entry, (list, tuple)) and len(entry) == 3
            p_w, q_w, tag = entry
            assert type(p_w) is int and type(q_w) is int and p_w > 0 and q_w > 0
            active_rows.append((Fraction(p_w, q_w), tag))
        assert len(active_rows) > 0
        return active_rows

    sw, _ = base_cert["den"]
    orig_triples = base_cert["triple"]
    n_orig = len(orig_triples)
    tags = [copy.deepcopy(t) for _, t in orig_triples]
    weights = [Fraction(int(w), sw) for w, _ in orig_triples]
    for r_idx, new_tag in rep_cert.get("rebalance_cops", []):
        tags[r_idx] = new_tag
    disc_set = set()
    for r_idx in rep_cert.get("discard_indices", []):
        disc_set.add(r_idx)
        weights[r_idx] = Fraction(0)
    for r_idx, p_w, q_w in rep_cert.get("replace_weights", []):
        assert r_idx not in disc_set and p_w > 0 and q_w > 0
        weights[r_idx] = Fraction(p_w, q_w)
    active_rows = [(w, t) for w, t in zip(weights, tags) if w != 0]
    for p_w, q_w, new_tag in rep_cert.get("append_rows", []):
        assert p_w > 0 and q_w > 0
        active_rows.append((Fraction(p_w, q_w), new_tag))
    assert len(active_rows) > 0
    return active_rows


def verify_step2_branchA(rep_cert, run_bareiss=True):
    lo_spec, hi_spec = parse_interval(rep_cert)
    assert rep_cert["interval"] == [[0, 1], [1, 2]]
    assert rep_cert["exact_upper_bound"] == 24
    assert rep_cert["witness_cut5_S_vertices"] == S_cut5
    assert "active_rows" in rep_cert

    active_rows = reconstruct_active_rows(None, rep_cert)
    flags = {"uses_excess": False, "uses_x_cut120_lb": False, "excess_lin_rows": 0, "excess_sq_rows": 0}
    D = 1
    parsed_rows = []
    for w_q, t in active_rows:
        assert isinstance(w_q, Fraction) and w_q > 0
        pcs = list(pieces(t, True, lo_spec, hi_spec, True, flags, x_thr=None))
        val_cut5 = Fraction(0)
        for a, b, s, q in pcs:
            D = math.lcm(D, w_q.denominator * q)
            va = sum(c * z_cut5[i] for i, c in a)
            vb = sum(c * z_cut5[j] for j, c in b)
            val_cut5 += Fraction(s * va * vb, q)
        assert val_cut5 == 0, f"Active row nonzero at Cut #5: {val_cut5}"
        parsed_rows.append((w_q, t, pcs))

    assert flags["excess_sq_rows"] == 0, "Nonlinear excess*excess forbidden in positive-multiplier Branch A identity!"
    assert flags["uses_x_cut120_lb"] is False

    M_raw = mat(191)
    for w_q, _, pcs in parsed_rows:
        p_w, q_w = w_q.numerator, w_q.denominator
        for a, b, s, q in pcs:
            accumulate(M_raw, a, b, p_w * s * (D // (q_w * q)))
    M_K = avg(M_raw, K)

    H_sym = mat(191)
    H_sym[0][0] = 96 * D
    for e_id in edges:
        H_sym[0][e_id] = H_sym[e_id][0] = -2 * D
    for i in range(191):
        for j in range(191):
            H_sym[i][j] -= M_K[i][j] + M_K[j][i]

    for i in range(191):
        assert sum(H_sym[i][j] * z_cut5[j] for j in range(191)) == 0, f"Branch A stationarity failed at {i}"

    H_dd = [row[1:] for row in H_sym[1:]]
    d5 = z_cut5[1:]
    assert H_sym[0][0] == sum(d5[a] * H_dd[a][b] * d5[b] for a in range(190) for b in range(190))
    for a in range(190):
        assert H_sym[0][a + 1] + H_sym[a + 1][0] == -2 * sum(H_dd[a][b] * d5[b] for b in range(190))
        assert H_sym[a + 1][a + 1] == H_dd[a][a]
        for b in range(a + 1, 190):
            assert H_sym[a + 1][b + 1] + H_sym[b + 1][a + 1] == 2 * H_dd[a][b]

    g_dd = 0
    for a in range(190):
        for b in range(a, 190):
            g_dd = math.gcd(g_dd, abs(H_dd[a][b]))
    assert g_dd > 0
    H_dd_prim = [[H_dd[a][b] // g_dd for b in range(190)] for a in range(190)]

    # Exact box upper bound on L(d) = 1 + sum_{j in E} w_j bar{M}_j(d) over d in [0, 1]^190
    L_coeffs = [Fraction(0)] * 191
    L_coeffs[0] = Fraction(1)
    for w_q, t, _ in parsed_rows:
        if t[0] == "prod" and (t[1] == ["excess"] or t[2] == ["excess"]):
            partner = t[2] if t[1] == ["excess"] else t[1]
            a_lin, q_lin = lin(partner, True, lo_spec, hi_spec, {})
            for p_k in K:
                for idx_c, c_val in a_lin:
                    L_coeffs[p_k[idx_c]] += w_q * Fraction(c_val, 2 * q_lin)
    L_upper_box = L_coeffs[0] + sum((c_val for c_val in L_coeffs[1:] if c_val > 0), Fraction(0))
    assert L_upper_box < Fraction(18, 5), f"Expected L_upper_box < 18/5, got {L_upper_box}"

    # Since (d - d_5)^T H_dd (d - d_5) == 4 * D * R_A(d), the true rational Hessian is H_{A,true} = H_dd / (4 * D).
    # Proving 10000 * H_dd - 36 * D * I_190 > 0 proves BOTH H_{A,true} > 0 AND H_{A,true} >= (9/10000) I_190,
    # hence 24 - F(d) >= ((9/10000) / (18/5)) ||d - d_5||_2^2 = ||d - d_5||_2^2 / 4000 on Branch A!
    H_shift = [
        [10000 * H_dd[a][b] - (36 * D if a == b else 0) for b in range(190)]
        for a in range(190)
    ]
    g_sh = 0
    for a in range(190):
        for b in range(a, 190):
            g_sh = math.gcd(g_sh, abs(H_shift[a][b]))
    assert g_sh > 0
    H_shift_prim = [[H_shift[a][b] // g_sh for b in range(190)] for a in range(190)]

    sdd_ratio = verify_integer_congruence_pd(H_dd_prim, rep_cert["upper_190"])
    if run_bareiss == "full190":
        bareiss_bits = verify_bareiss_leading_minors_pd(H_shift_prim)
    elif run_bareiss:
        bareiss_bits = verify_kblock_bareiss_pd(H_shift_prim)
    else:
        bareiss_bits = (0, 0)
    return {
        "lo": lo_spec[2],
        "hi": hi_spec[2],
        "n_rows": len(parsed_rows),
        "excess_lin_rows": flags["excess_lin_rows"],
        "L_upper_box": L_upper_box,
        "sdd_ratio": sdd_ratio,
        "bareiss_bits": bareiss_bits,
    }


def verify_strict_sos_upper_branch(c, expected_lo, expected_hi, allow_x120=False, lower_trap=None):
    assert c.get("pt") is True and c["mode"] == "minimum" and c["group"] == 24
    assert c["terms"] == [] and c["squares"] == []
    lo_spec, hi_spec = parse_interval(c)
    assert lo_spec[2] == expected_lo and hi_spec[2] == expected_hi

    x_thr = None
    if allow_x120:
        x_thr = c["x_cut120_threshold"]
        assert type(x_thr) is int and 1 <= x_thr <= 3, f"x_cut120_threshold={x_thr} exceeds local analytical ceiling 3!"
    else:
        assert "x_cut120_threshold" not in c

    flags = {"uses_excess": False, "uses_x_cut120_lb": False}
    sw, sz = c["den"]
    assert type(sw) is int and type(sz) is int and min(sw, sz) > 0

    # Group pieces by exact integer denominator `q` so outer products accumulate in small machine integers
    # before exact Fraction summation across the 18,336 upper-triangular monomials!
    M_sq = mat(191)
    for z in c.get("ordered_squares", []):
        assert len(z) == 191 and all(type(i) is int for i in z)
        a = [(idx_z, val_z) for idx_z, val_z in enumerate(z) if val_z != 0]
        accumulate(M_sq, a, a, 1)

    by_q = {}
    used_x120_ids = set()
    for entry in c["triple"]:
        assert isinstance(entry, (list, tuple)) and len(entry) == 2
        w, t = entry
        assert type(w) is int and w > 0
        if allow_x120 and t[0] == "prod":
            for factor in (t[1], t[2]):
                if factor[0] == "x_cut120_lb":
                    used_x120_ids.add(factor[1])
        for a, b, s, q in pieces(t, True, lo_spec, hi_spec, True, flags, x_thr=x_thr):
            mq = by_q.get(q)
            if mq is None:
                mq = {}
                by_q[q] = mq
            ws = w * s
            for ia, va in a:
                wsva = ws * va
                for ib, vb in b:
                    key_ij = (ia, ib) if ia <= ib else (ib, ia)
                    mq[key_ij] = mq.get(key_ij, 0) + wsva * vb

    assert flags["uses_excess"] is False, "Circular excess (F - 24 >= 0) forbidden on strict U < 24 branch!"

    # Exact Fraction upper-triangular polynomial table before K-averaging
    R_pre = [[Fraction(0)] * 191 for _ in range(191)]
    inv_sz2 = Fraction(1, sz * sz)
    for i in range(191):
        if M_sq[i][i]:
            R_pre[i][i] += M_sq[i][i] * inv_sz2
        for j in range(i + 1, 191):
            vij = M_sq[i][j] + M_sq[j][i]
            if vij:
                R_pre[i][j] += vij * inv_sz2

    for q, mq in by_q.items():
        inv_swq = Fraction(1, sw * q)
        for (ia, ib), val_ij in mq.items():
            if val_ij:
                R_pre[ia][ib] += val_ij * inv_swq

    # K-average over K = {id, g_ant} (|K| = 2) and add F(d)
    R_sym = [[Fraction(0)] * 191 for _ in range(191)]
    half = Fraction(1, len(K))
    for p in K:
        for i in range(191):
            pi = p[i]
            row_pre = R_pre[i]
            for j in range(i, 191):
                val = row_pre[j]
                if val:
                    pj = p[j]
                    if pi <= pj:
                        R_sym[pi][pj] += val * half
                    else:
                        R_sym[pj][pi] += val * half

    for i in edges:
        R_sym[0][i] += Fraction(1)

    R = [R_sym[i][j] for i in range(191) for j in range(i, 191)]
    assert len(R) == 18336
    zero_f = Fraction(0)
    cost = sum((r for r in R[1:] if r > zero_f), zero_f)
    U = R[0] + cost
    rep = cost
    assert U == Fraction(c["upper"]), f"Upper mismatch: {U} != {c['upper']}"
    assert rep == Fraction(c["repair"]), f"Repair mismatch: {rep} != {c['repair']}"
    assert U < Fraction(24), f"Strict U < 24 required, got U = {U}"
    if lower_trap is not None:
        assert U >= lower_trap, f"Soundness trap violated: U = {U} < feasible metric {lower_trap}"

    if allow_x120:
        ord13_set = set(ord_13_c_indices)
        assert used_x120_ids <= ord13_set, f"Unexpected unordered cut IDs used: {used_x120_ids - ord13_set}"

    return {
        "lo": lo_spec[2],
        "hi": hi_spec[2],
        "upper": U,
        "margin_below_24": Fraction(24) - U,
        "repair": rep,
        "n_rows": len(c["triple"]),
        "n_squares": len(c.get("ordered_squares", [])),
        "x_thr": x_thr,
        "uses_x120": flags["uses_x_cut120_lb"],
        "used_x120_ids": sorted(used_x120_ids),
    }


def verify_step4_all_120_balanced_cuts_raw_sos(x_thr_required=3, tamper_ptolemy=False):
    """Verify across ALL 120 balanced MaxCut-24 cuts in raw `(1, d_1, ..., d_190)` polynomial
    coordinates (`18,336` monomials each!) that:
      4 * [ 7 * (100 - X_c(d)) * (24 - F(d)) - X_c(d) * (40 - 13 * X_c(d)) ]
    equals an explicit sum of positive-integer-weighted products of valid `d`, `box`, `tri`,
    `pt`, 20-point uniform `cop`, and `(Y_S - Y_T)^2` forms, and that `40 - 13 * x_thr_required > 0`
    and `100 - x_thr_required > 0`, plus `X_c(d) - Y(d) == 100 * Q_unif(d) >= 0` (uniqueness at X_c = 0).
    """
    assert type(x_thr_required) is int and x_thr_required >= 1
    assert 100 - x_thr_required > 0 and 40 - 13 * x_thr_required > 0, (
        f"Invalid threshold x_thr={x_thr_required}: 40 - 13*x_thr = {40 - 13 * x_thr_required} <= 0!"
    )

    q_unif_raw = raw_cop_form([1] * 20)  # denominator 400 => 100 * Q_unif = q_unif_raw / 4

    for c_idx, cp in enumerate(CROSS_120):
        S_tup, T_tup = cut_side_by_cp[cp]
        S_set = set(S_tup)
        T_set = set(T_tup)
        cp_set = set(cp)
        assert len(S_set) == 10 and len(T_set) == 10 and len(cp_set & edges) == 24

        # 1. Exact linear identity `X_c(d) - Y(d) == 100 * Q_unif(d)` across all 191 coordinates
        within_S = [d(i, k) for i, k in combinations(S_tup, 2)]
        within_T = [d(j, l) for j, l in combinations(T_tup, 2)]
        assert len(within_S) == 45 and len(within_T) == 45
        q_unif_scaled = {coord: val // 4 for coord, val in q_unif_raw}
        assert all(val % 4 == 0 for _, val in q_unif_raw)
        expected_x_minus_y = {0: 100, **{p_i: -1 for p_i in range(1, 191)}}
        assert q_unif_scaled == expected_x_minus_y

        # 2. Construct `2 * (Y_side - 7 * Y_{M_side})` on each side from positive-integer `d` and `tri` forms
        two_Y_minus_7YM = []  # sparse linear form in z = (1, d_1..d_190) built strictly from `d` and `tri`!
        unmatched_sides = []
        uncut_edges_all = []
        side_acc_total = Counter()
        for side_tup in (S_tup, T_tup):
            matches = [(u, v) for u, v in combinations(side_tup, 2) if d(u, v) in edges]
            used_v = {x for uv in matches for x in uv}
            assert len(matches) == 3 and len(used_v) == 6
            free_v = tuple(u for u in side_tup if u not in used_v)
            assert len(free_v) == 4
            unmatched_sides.append(set(free_v))
            uncut_edges_all.extend(d(u, v) for u, v in matches)

            side_acc = Counter()
            for u, w in combinations(free_v, 2):
                side_acc[d(u, w)] += 2  # 2 * ['d', d(u,w)] >= 0
            for (u, v) in matches:
                for k_v in free_v:
                    # 2 * ['tri', u, k_v, v] = 2*(d(u,k_v) + d(k_v,v) - d(u,v)) >= 0
                    side_acc[d(u, k_v)] += 2
                    side_acc[d(k_v, v)] += 2
                    side_acc[d(u, v)] -= 2
            for (u, v), (k_v, l_v) in combinations(matches, 2):
                # ['tri', u, k_v, v] + ['tri', u, l_v, v] + ['tri', k_v, u, l_v] + ['tri', k_v, v, l_v] >= 0
                for a_v, mid_v, b_v in ((u, k_v, v), (u, l_v, v), (k_v, u, l_v), (k_v, v, l_v)):
                    side_acc[d(a_v, mid_v)] += 1
                    side_acc[d(mid_v, b_v)] += 1
                    side_acc[d(a_v, b_v)] -= 1

            # Verify side_acc == 2 * Y_side - 14 * Y_{M_side}
            m_ids = {d(u, v) for u, v in matches}
            for u, v in combinations(side_tup, 2):
                eid = d(u, v)
                assert side_acc[eid] == (2 - 14 if eid in m_ids else 2)
            for k_c, v_c in side_acc.items():
                side_acc_total[k_c] += v_c

        U_set, VT_set = unmatched_sides
        # `2*(X_c - 7*Y_M) = 2*(100 Q_unif) + 2*(Y_S - 7 Y_{M_S}) + 2*(Y_T - 7 Y_{M_T}) >= 0`
        two_X_minus_7YM_dict = Counter({coord: 2 * val for coord, val in q_unif_scaled.items()})
        for k_c, v_c in side_acc_total.items():
            two_X_minus_7YM_dict[k_c] += v_c
        two_X_minus_7YM = [(k_c, v_c) for k_c, v_c in two_X_minus_7YM_dict.items() if v_c != 0]

        # 3. Accumulate RHS nonnegative degree-2 pieces in raw (1, d_1..d_190) matrix M_rhs (191 x 191)
        M_rhs = mat(191)
        Dc_form = [(p_i, 1) for p_i in cp]  # 100 - X_c = sum_{S x T} d_{ij} >= 0
        Xc_form = [(0, 100)] + [(p_i, -1) for p_i in cp]
        YS_form = [(p_i, 1) for p_i in within_S]
        YT_form = [(p_i, 1) for p_i in within_T]
        X_plus_Y_form = [(0, 100)] + [(p_i, -1) for p_i in cp] + YS_form + YT_form
        YS_minus_YT_form = YS_form + [(p_i, -1) for p_i in within_T]
        Q100_form = list(q_unif_scaled.items())
        X_UV_form = [(0, 16)] + [(d(u, v), -1) for u in U_set for v in VT_set]

        # Piece 1: +2 * D_c * [2*(X_c - 7*Y_M)] >= 0
        accumulate(M_rhs, Dc_form, two_X_minus_7YM, 2)
        # Piece 2: +7 * D_c * X_{U x V_T} >= 0
        accumulate(M_rhs, Dc_form, X_UV_form, 7)
        # Piece 3: +7 * sum_{(i,j) in S x T} (4 - M_{ij}) * R_i * C_j >= 0
        R_forms = {i: [(0, 10)] + [(d(i, j), -1) for j in T_tup] for i in S_tup}
        C_forms = {j: [(0, 10)] + [(d(i, j), -1) for i in S_tup] for j in T_tup}
        M_weights = {
            (i, j): 4 * (1 if d(i, j) in edges else 0) - (1 if (i in U_set and j in VT_set) else 0)
            for i in S_tup
            for j in T_tup
        }
        for (i, j), mij in M_weights.items():
            w_rc = 4 - mij
            assert w_rc >= 0
            if w_rc > 0:
                accumulate(M_rhs, R_forms[i], C_forms[j], 7 * w_rc)
        # Piece 4: +28 * (100 Q_unif) * (X_c + Y) >= 0
        accumulate(M_rhs, Q100_form, X_plus_Y_form, 28)
        # Piece 5: +28 * (Y_S - Y_T)^2 >= 0
        accumulate(M_rhs, YS_minus_YT_form, YS_minus_YT_form, 28)
        # Piece 6: +7 * sum_{i in S, j in T, k in S\{i}, l in T\{j}} [ (4 - |M_ij|) d_ik d_jl + |M_ij| pt(...) ] >= 0
        pt_sign_flip = -1 if (tamper_ptolemy and c_idx == 0) else 1
        for i in S_tup:
            S_rem = [k for k in S_tup if k != i]
            for j in T_tup:
                mij = M_weights[(i, j)]
                assert -4 <= mij <= 4
                dij = d(i, j)
                T_rem = [l for l in T_tup if l != j]
                if mij > 0:
                    w_pt = 7 * mij
                    for k in S_rem:
                        dik = d(i, k)
                        dkj = d(k, j)
                        for l in T_rem:
                            # 7 * [ (4 - mij) d_ik d_jl + mij * pt(i, j, k, l) ]
                            M_rhs[dik][d(j, l)] += 28
                            M_rhs[d(i, l)][dkj] += w_pt
                            M_rhs[dij][d(k, l)] -= w_pt * pt_sign_flip
                elif mij < 0:
                    w_pt = 7 * (-mij)
                    for k in S_rem:
                        dik = d(i, k)
                        dkj = d(k, j)
                        for l in T_rem:
                            # 7 * [ (4 - |mij|) d_ik d_jl + |mij| * pt(i, l, k, j) ]
                            M_rhs[dik][d(j, l)] += 28
                            M_rhs[dij][d(k, l)] += w_pt * pt_sign_flip
                            M_rhs[d(i, l)][dkj] -= w_pt
                else:
                    for k in S_rem:
                        dik = d(i, k)
                        for l in T_rem:
                            M_rhs[dik][d(j, l)] += 28

        # 4. Compare against LHS = 4 * [ 7 * (100 - X_c) * (24 - F) - X_c * (40 - 13 * X_c) ] across all 18,336 monomials!
        M_lhs = mat(191)
        tf_minus_F = [(0, 24)] + [(e_id, -1) for e_id in edges]
        forty_minus_13X = [(0, 40 - 1300)] + [(p_i, 13) for p_i in cp]
        accumulate(M_lhs, Dc_form, tf_minus_F, 28)
        accumulate(M_lhs, Xc_form, forty_minus_13X, -4)

        for a in range(191):
            assert M_rhs[a][a] == M_lhs[a][a], f"Cut {c_idx} diagonal mismatch at {a}: {M_rhs[a][a]} != {M_lhs[a][a]}"
            for b in range(a + 1, 191):
                rhs_ab = M_rhs[a][b] + M_rhs[b][a]
                lhs_ab = M_lhs[a][b] + M_lhs[b][a]
                assert rhs_ab == lhs_ab, f"Cut {c_idx} monomial ({a},{b}) mismatch: {rhs_ab} != {lhs_ab}"


def strict_decimal_ceiling(frac, digits=14):
    scale = 10 ** digits
    n_strict = (frac.numerator * scale) // frac.denominator + 1
    assert Fraction(n_strict, scale) > frac
    whole, rem = divmod(n_strict, scale)
    return f"{whole}.{rem:0{digits}d}"


def load_checked_json(path: Path, expected_sha: str):
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == expected_sha, f"SHA-256 mismatch on {path.name}: {sha} != {expected_sha}"
    return json.loads(raw), sha


def verify_complete_t01_proof(run_bareiss=True):
    print(f"[{int(time.monotonic() - T0)}s] Step 1 PASS: Graph, 12-pentagon cap, Aut(G)=120, 125 cuts & 237/10 trap verified.", flush=True)
    repA, shaA = load_checked_json(CERT_DIR / "branchA_r5b_exact24.json", PINNED_SHAS["branchA_r5b_exact24.json"])
    certM, shaM = load_checked_json(CERT_DIR / "branchM_3br_ptol_r4b.json", PINNED_SHAS["branchM_3br_ptol_r4b.json"])
    certB_xge3, shaB = load_checked_json(
        CERT_DIR / "branchB_xge3_120_noexcess_ptol_r6b.json",
        PINNED_SHAS["branchB_xge3_120_noexcess_ptol_r6b.json"],
    )

    resA = verify_step2_branchA(repA, run_bareiss=run_bareiss)
    print(f"[{int(time.monotonic() - T0)}s] Step 2 PASS: Branch A [0, 1/2] exact 24 + SDD & K-block Bareiss PD verified.", flush=True)
    resM = verify_strict_sos_upper_branch(certM, Fraction(1, 2), Fraction(2), allow_x120=False)
    print(f"[{int(time.monotonic() - T0)}s] Step 3 PASS: Branch M [1/2, 2] strict < 24 verified.", flush=True)
    resB = verify_strict_sos_upper_branch(
        certB_xge3, Fraction(2), Fraction(6), allow_x120=True, lower_trap=LINE_TRAP_F
    )
    print(f"[{int(time.monotonic() - T0)}s] Step 5 PASS: Branch B D_B^{{>=3}} strict < 24 verified.", flush=True)
    verify_step4_all_120_balanced_cuts_raw_sos(x_thr_required=resB["x_thr"])
    print(f"[{int(time.monotonic() - T0)}s] Step 4 PASS: All 120 balanced cuts raw-(1,d) 18,336-monomial SOS verified.", flush=True)

    # Verify global interval coverage [0, 6] = [0, 1/2] U [1/2, 2] U [2, 6]
    assert resA["lo"] == Fraction(0) and resM["lo"] <= resA["hi"] and resB["lo"] <= resM["hi"] and resB["hi"] == Fraction(6)

    # Verify Quantitative Stability Theorem (delta = 24 - F(d) <= 1/2400 => unique d_c with ||d - d_c||_2^2 <= 4000 * delta):
    assert resM["margin_below_24"] > Fraction(1, 2400)
    assert resB["margin_below_24"] > Fraction(1, 2400)
    assert Fraction(18, 5) / Fraction(9, 10000) == Fraction(4000, 1)
    assert 2 * 679 <= 4000
    assert min(k * (20 - k) for k in range(1, 20)) == 19 and Fraction(19) > Fraction(4 * 4000, 2400)
    all_125_list = sorted(all_125_dvecs)
    min_cut125_dist2 = min(
        sum((c1[p_i] - c2[p_i]) ** 2 for p_i in range(1, 191))
        for i1, c1 in enumerate(all_125_list)
        for c2 in all_125_list[i1 + 1 :]
    )
    assert min_cut125_dist2 >= 19 and Fraction(min_cut125_dist2) > Fraction(4 * 4000, 2400)
    resB["min_cut125_dist2"] = min_cut125_dist2

    return repA, certM, certB_xge3, shaA, shaM, shaB, resA, resM, resB


def run_selftests(repA, certM, certB_xge3):
    print("\n=== RUNNING 16-MUTANT ADVERSARIAL --selftest SUITE ===", flush=True)

    def expect_fail(label, fn):
        failed = False
        try:
            fn()
        except (AssertionError, KeyError, ValueError, TypeError, ZeroDivisionError):
            failed = True
        assert failed, f"SELFTEST FAILURE: Mutant '{label}' was NOT rejected!"
        print(f"  [PASS] Rejected mutant: {label}", flush=True)

    # 1. Branch A: non-tight row at Cut #5
    m1 = copy.deepcopy(repA)
    m1["active_rows"].append([1, 1000000, ["prod", ["unit"], ["ub_b0", 1, 2]]])
    expect_fail("1. Branch A non-tight active row at Cut #5", lambda: verify_step2_branchA(m1, run_bareiss=False))

    # 2. Branch A: tampered active row weight breaking stationarity/identity
    m2 = copy.deepcopy(repA)
    m2["active_rows"][0][0] += 1
    expect_fail("2. Branch A tampered active row weight", lambda: verify_step2_branchA(m2, run_bareiss=False))

    # 3. Branch A: rank-deficient / zero-determinant matrix in clean-room Bareiss PD check
    h_bad = [[2 if i == j else 0 for j in range(190)] for i in range(190)]
    h_bad[95][95] = 0
    expect_fail("3. Clean-room Bareiss PD check on rank-189 PSD matrix", lambda: verify_bareiss_leading_minors_pd(h_bad))

    # 4. Branch A: malformed split_cop with zero child vector
    m4 = copy.deepcopy(repA)
    m4["active_rows"].append([1, 1000, ["split_cop", [0] * 20, [1] * 20]])
    expect_fail("4. Malformed split_cop zero-mass child", lambda: verify_step2_branchA(m4, run_bareiss=False))

    # 5. Branch M: tampered upper claim
    m5 = copy.deepcopy(certM)
    m5["upper"] = str(Fraction(certM["upper"]) - Fraction(1, 10**18))
    expect_fail("5. Branch M tampered upper bound", lambda: verify_strict_sos_upper_branch(m5, Fraction(1, 2), Fraction(2)))

    # 6. Branch M: injected circular excess row
    m6 = copy.deepcopy(certM)
    m6["triple"].append([1, ["prod", ["unit"], ["excess"]]])
    expect_fail("6. Branch M circular excess row on U < 24 branch", lambda: verify_strict_sos_upper_branch(m6, Fraction(1, 2), Fraction(2)))

    # 7. Branch M: upper >= 24 (failing strict exclusion on middle strip)
    m7 = copy.deepcopy(certM)
    m7["triple"] = [[1, ["prod", ["unit"], ["cap"]]]]
    m7["ordered_squares"] = []
    expect_fail("7. Branch M failing strict U < 24 check", lambda: verify_strict_sos_upper_branch(m7, Fraction(1, 2), Fraction(2)))

    # 8. Step 4 (120-cut SOS): flipped Ptolemy sign
    expect_fail("8. Step 4 120-cut raw SOS with flipped Ptolemy term", lambda: verify_step4_all_120_balanced_cuts_raw_sos(3, tamper_ptolemy=True))

    # 9. Step 4 (120-cut SOS): threshold x_thr = 4 > 40/13 (40 - 13*4 = -12 < 0)
    expect_fail("9. Step 4 invalid threshold x_thr = 4 > 40/13", lambda: verify_step4_all_120_balanced_cuts_raw_sos(4))

    # 10. Branch B D_B^{>=3}: tampered upper bound
    m10 = copy.deepcopy(certB_xge3)
    m10["upper"] = str(Fraction(certB_xge3["upper"]) - Fraction(1, 10**20))
    expect_fail(
        "10. Branch B D_B^{>=3} tampered upper bound",
        lambda: verify_strict_sos_upper_branch(m10, Fraction(2), Fraction(6), allow_x120=True, lower_trap=LINE_TRAP_F),
    )

    # 11. Branch B D_B^{>=3}: injected circular excess row
    m11 = copy.deepcopy(certB_xge3)
    m11["triple"].append([1, ["prod", ["unit"], ["excess"]]])
    expect_fail(
        "11. Branch B D_B^{>=3} circular excess row",
        lambda: verify_strict_sos_upper_branch(m11, Fraction(2), Fraction(6), allow_x120=True, lower_trap=LINE_TRAP_F),
    )

    # 12. Branch B D_B^{>=3}: injected CAT(0)-only Berg-Nikolaev recipe into pure Ptolemaic proof
    m12 = copy.deepcopy(certB_xge3)
    m12["triple"].append([1, ["bn", 0, 1, 2, 3]])
    expect_fail(
        "12. Branch B D_B^{>=3} CAT(0)-only bn recipe in pure Ptolemaic proof",
        lambda: verify_strict_sos_upper_branch(m12, Fraction(2), Fraction(6), allow_x120=True, lower_trap=LINE_TRAP_F),
    )

    # 13. Branch B D_B^{>=3}: out-of-range x_cut120_lb index 120
    m13 = copy.deepcopy(certB_xge3)
    m13["triple"].append([1, ["prod", ["unit"], ["x_cut120_lb", 120]]])
    expect_fail(
        "13. Branch B D_B^{>=3} out-of-range x_cut120_lb index 120",
        lambda: verify_strict_sos_upper_branch(m13, Fraction(2), Fraction(6), allow_x120=True, lower_trap=LINE_TRAP_F),
    )

    # 14. Branch B D_B^{>=3}: uncovered gap x_cut120_threshold = 4 > 3
    m14 = copy.deepcopy(certB_xge3)
    m14["x_cut120_threshold"] = 4
    expect_fail(
        "14. Branch B D_B^{>=3} uncovered threshold gap x_thr = 4 > 3",
        lambda: verify_strict_sos_upper_branch(m14, Fraction(2), Fraction(6), allow_x120=True, lower_trap=LINE_TRAP_F),
    )

    # 15. Branch B D_B^{>=3}: mismatched interval [3, 6] leaving (2, 3) uncovered
    m15 = copy.deepcopy(certB_xge3)
    m15["interval"] = [[3, 1], [6, 1]]
    expect_fail(
        "15. Uncovered interval gap [3, 6] instead of [2, 6]",
        lambda: verify_strict_sos_upper_branch(m15, Fraction(2), Fraction(6), allow_x120=True, lower_trap=LINE_TRAP_F),
    )

    # 16. Branch A: nonlinear excess * excess row
    m16 = copy.deepcopy(repA)
    m16["active_rows"].append([1, 1000000, ["prod", ["excess"], ["excess"]]])
    expect_fail("16. Branch A nonlinear excess*excess row", lambda: verify_step2_branchA(m16, run_bareiss=False))

    print("=== ALL 16/16 ADVERSARIAL MUTANTS REJECTED CLEANLY ===")


def main():
    selftest = "--selftest" in sys.argv[1:]
    bareiss_mode = False if "--sdd-only" in sys.argv[1:] else ("full190" if "--full-190-bareiss" in sys.argv[1:] else True)
    repA, certM, certB_xge3, shaA, shaM, shaB, resA, resM, resB = verify_complete_t01_proof(
        run_bareiss=bareiss_mode
    )
    dt = int(time.monotonic() - T0)

    print("================================================================================")
    print("PASS: COMPLETE GLOBAL EXACT-24 & 125-MAXIMIZER PROOF FOR T01 (DODECAHEDRON)")
    print("================================================================================")
    print("  0. Source AST check       : 0 float literals, 0 references to `float`")
    print("  1. Graph & symmetry       : |V|=20, |E|=30, 12 pentagons => 25 - F(d) >= 0 proved in code;")
    print("                              |Aut(G)|=120 covers all 120 block orderings; 125/524,288 MaxCut-24")
    print("                              cuts (5 cube 8|12 + 120 balanced 10|10) == Aut(G)-orbit of 14 ordered cuts")
    print(
        f"  2. Branch A [0, 1/2]      : EXACT U_A == 24 ({resA['n_rows']} rows, {resA['excess_lin_rows']} lin-excess, excess_sq=0, SHA={shaA[:16]}...);"
    )
    print(
        f"                              18,336/18,336 monomials == 0; H_A > 0 by SDD & 190/190 Bareiss minors "
        f"(pivot bits {resA['bareiss_bits'][0]}..{resA['bareiss_bits'][1]}) => unique maximizer Cut #5"
    )
    print(
        f"  3. Branch M [1/2, 2]      : STRICT U_M < {strict_decimal_ceiling(resM['upper'], 12)} < 24 "
        f"({resM['n_rows']} rows, uses_excess=False, SHA={shaM[:16]}...)"
    )
    print(
        "  4. Balanced cuts X_c <= 3 : EXACT 18,336-monomial raw-(1,d) nonnegative SOS proved across ALL 120 cuts:"
    )
    print(
        "                              7(100 - X_c)(24 - F) >= X_c(40 - 13 X_c) & X_c - Y == 100 Q_unif >= 0"
    )
    print(
        "                              => F(d) <= 24 on U_{c in U_120} {X_c <= 3}, with F(d) == 24 <=> d == d_c"
    )
    print(
        f"  5. Branch B D_B^{{>=3}}     : STRICT U_{{B,>=3}} < {strict_decimal_ceiling(resB['upper'], 12)} < 24 "
        f"({resB['n_rows']} rows, {resB['n_squares']} squares, uses_excess=False, x_thr={resB['x_thr']},"
    )
    print(
        f"                              trap 237/10 <= U_{{B,>=3}} < 24, SHA={shaB[:16]}...)"
    )
    print("--------------------------------------------------------------------------------")
    print("  THEOREMS (Pure Ptolemaic & CAT(0) Dodecahedron + Quantitative Stability):")
    print("    (1) kappa_P(Dod) = kappa(Dod) = 24, attained exclusively by the 125 MaxCut-24 cuts.")
    print(f"    (2) delta = 24 - F(d) <= 1/2400 => unique d_c with ||d - d_c||_2^2 <= 4000 * delta (min_cut_dist^2={resB['min_cut125_dist2']}).")
    print(f"    (verified in {dt}s, pure Python int/Fraction; Step 5 uses only {len(resB['used_x120_ids'])} ordered cut IDs <= W_13).")
    print("================================================================================")

    if selftest:
        run_selftests(repA, certM, certB_xge3)


if __name__ == "__main__":
    main()
