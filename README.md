# Sharp Ptolemaic and CAT(0) Metric Bounds on the Regular Dodecahedron and Classification of All 125 Maximizers

Companion manuscript, standalone zero-float Python standard-library verifier, and exact rational degree-two certificates for:

> **Justin Bronder**, *Sharp Ptolemaic and CAT(0) Metric Bounds on the Regular Dodecahedron and Classification of All 125 Maximizers* (December 17, 2026). Permanent Zenodo archive: `https://doi.org/10.5281/zenodo.25349081` (Hexagon preprint submitted Dec 17, 2026; Dec 16–17 priority screens clear).

---

## 1. Main Results

1. **Unconditional Ptolemaic and CAT(0) Metric Bound and Rigidity (Theorem 1.1):** For every $20$-point Ptolemaic (and hence every $\mathrm{CAT}(0)$, by Foertsch--Lytchak--Schroeder 2007, *IMRN* `rnm100`, Theorem 1.3) pseudometric $d$ on the regular dodecahedron $G = (V, E)$ ($|V| = 20$, $|E| = 30$, $190$ pairs) satisfying Zhou's normalized copositive diameter bound $\mathcal{C}(d) \le 1$,
   $$F(d) := \sum_{\{u, v\} \in E} d_{uv} \le 24,$$
   with equality $F(d) = 24$ **if and only if** $d$ is one of the **125 maximum-cut pseudometrics** ($5$ unbalanced $8 \mid 12$ inscribed-cube cuts + $120$ balanced $10 \mid 10$ cuts, every one of which satisfies $\mathcal{C}(d_c) = 1$ and pulls back the geodesic $\mathbb{R}^1$ metric via $\{0, 1\} \subset \mathbb{R}^1$).
2. **Unconditional Quantitative Stability (Theorem 1.2):** Whenever $\delta := 24 - F(d) \le 1/2400$, there is a unique nearest maximum-cut pseudometric $d_c$ among the $125$ cuts, satisfying $\|d - d_c\|_2^2 \le 4000\,\delta$ (with pairwise cut separation $\|d_{c_1} - d_{c_2}\|_2^2 \ge 36$).
3. **Conditional Graph-Tensor Asymptotic Rank and Spectral Rigidity (Corollary 1.4):** Whereas Theorems 1.1 and 1.2 are unconditional metric inequalities, conditional on external spectral-duality inputs from unrefereed preprints---specifically, hypotheses `(H1), (H3), (H5), (H6)` of Tomar's Proposition 8.4 (`hexagon:2612.00226v5`, pp. 8, 23--24), or Zhou's copositive wire-price bound (`arXiv:2610.34273v3`, Lemma 5.1) together with OpenAI's price calculus, geodesic-extension, and spectral $\mathrm{CAT}(0)$ theorems (Nov 24, 2026, Section 2.2, Corollary 3.4, and Theorem 4.3) as compiled in Anand (`arXiv:2611.36285v1`, Section 2.2)---$\widetilde{\mathrm{R}}_{\mathbb{F}}(\mathsf{GT}_n(\mathrm{Dod})) = n^{24}$ for every field $\mathbb{F}$ and integer $n \ge 2$, and the maximizing points in the labeled $20$-party asymptotic spectrum are precisely the $125$ maximum-cut matrix-rank functionals.

Companion preprints in this series: Petersen graph $\kappa = \kappa_P = 12$ (`arXiv:2612.10117`) and Petersen line graph $\kappa = \kappa_P = 64/3$ (`hexagon:2612.03183`, Zenodo `https://doi.org/10.5281/zenodo.25308616`).

---

## 2. Repository Layout

- `paper/dodecahedron_ptolemaic_cat0.tex` — Authoritative `pdfLaTeX` manuscript source.
- `paper/dodecahedron_ptolemaic_cat0.pdf` — Compiled manuscript PDF (`16` pages, `3` tables).
- `verifier/verify_dodecahedron_exact24.py` — Standalone, zero-float Python standard-library verifier (`0` float literals and `0` references to `float`, enforced by `ast.parse`; refuses `python -O`) checking all five proof components, Quantitative Stability (Theorem 1.2), the $W_{13}$ cut-index restriction ($\mathcal{D}_B^{\ge 3, W}$) of Step 5, and $16$ adversarial mutations.
- `verifier/flint_verify_branchB_xge3.py` — Optional `python-flint` (`fmpz`/`fmpq` C-library) cross-check of the Step 5 box-repair bound.
- `verifier/SHA256SUMS` — SHA-256 manifest of all verifier scripts and certificates.
- `verifier/certificates/` — Self-contained three-certificate bundle ($9.85\text{ MB}$ total):
  1. `branchA_r5b_exact24.json` (`1.21 MB`, SHA-256 `f503886ed8501df5d9df84843c70a159fb3c1d15e12dedeed913119749cde9bb`)
  2. `branchM_3br_ptol_r4b.json` (`4.37 MB`, SHA-256 `0d3776bb3bc10add760c8474267aeac1671922d809040b6d4d7c859428267097`)
  3. `branchB_xge3_120_noexcess_ptol_r6b.json` (`4.26 MB`, SHA-256 `98213d7731d0944ddfdf327d47dbe5b91bb8008746f235cab8b2f0a8990c3705`)

---

## 3. One-Command Verification

Requires only Python 3.10+ (zero third-party packages):

```bash
# Full 5-step + stability zero-float replay with (100, 90) K-block Bareiss 190/190 minors + 16-mutant selftest (~140s)
python -I -B -S verifier/verify_dodecahedron_exact24.py --selftest

# Fast SDD-only mode + 16-mutant selftest (~35s)
python -I -B -S verifier/verify_dodecahedron_exact24.py --sdd-only --selftest

# Optional unblocked 190x190 Bareiss leading principal minors (~19 min)
python -I -B -S verifier/verify_dodecahedron_exact24.py --full-190-bareiss

# Optional python-flint fmpq C-library cross-check of Step 5 (~15s)
uv run --with python-flint python verifier/flint_verify_branchB_xge3.py
```

## License

Apache License 2.0 (see `LICENSE`).
