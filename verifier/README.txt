Companion Exact Rational Verification Suite
===========================================

Paper : Sharp Ptolemaic and CAT(0) Metric Bounds on the Regular Dodecahedron
        and Classification of All 125 Maximizers
Author: Justin Bronder (Corabo Inc., ORCID: 0009-0006-0452-8314, bronder@corabo.com)
Repo  : https://github.com/Aargau/dodecahedron-ptolemaic-cat0
Date  : December 16, 2026

Contents
--------
- verify_dodecahedron_exact24.py             : Standalone, zero-float Python standard-library verifier
                                               (0 float literals and 0 references to float, enforced via
                                               ast.parse; refuses python -O) checking all 5 proof steps,
                                               Quantitative Stability (Theorem 1.2), the W_13 cut-index
                                               restriction, and 16 adversarial mutations.
- flint_verify_branchB_xge3.py               : Author-side python-flint (fmpz/fmpq C-library) cross-check
                                               of Step 5 (branchB_xge3_120_noexcess_ptol_r6b.json).
- certificates/branchA_r5b_exact24.json      : Step 2 exact-24 centered certificate on b_1 in [0, 1/2]
                                               (9,075 positive rational rows; SHA-256:
                                               f503886ed8501df5d9df84843c70a159fb3c1d15e12dedeed913119749cde9bb).
- certificates/branchM_3br_ptol_r4b.json     : Step 3 witness-free certificate on b_1 in [1/2, 2]
                                               (40,434 rows, 191 squares, uses_excess=False; SHA-256:
                                               0d3776bb3bc10add760c8474267aeac1671922d809040b6d4d7c859428267097).
- certificates/branchB_xge3_120_noexcess_ptol_r6b.json
                                             : Step 5 witness-excised certificate on b_1 in [2, 6], X_c >= 3
                                               (42,210 rows, 191 squares, uses_excess=False; SHA-256:
                                               98213d7731d0944ddfdf327d47dbe5b91bb8008746f235cab8b2f0a8990c3705).
- SHA256SUMS                                 : SHA-256 digests of all scripts and certificates.

Requirements
------------
- Primary verifier (verify_dodecahedron_exact24.py): Python 3.10+ standard library ONLY
  (tested on Python 3.12 / 3.13 / 3.14; zero third-party dependencies).
- Optional C-library cross-check (flint_verify_branchB_xge3.py): python-flint >= 0.6.0.

Replay Commands (run from this directory or from parent directory)
------------------------------------------------------------------
1. Full 5-step + stability exact replay with (100, 90) K-block Bareiss 190/190 leading
   principal minors and 16-mutant adversarial self-test (~140 s):

     python -I -B -S verify_dodecahedron_exact24.py --selftest

2. Fast SDD-only mode + 16-mutant self-test (~35 s):

     python -I -B -S verify_dodecahedron_exact24.py --sdd-only --selftest

3. Optional unblocked 190x190 Bareiss leading principal minors (~19 min):

     python -I -B -S verify_dodecahedron_exact24.py --full-190-bareiss

4. Optional python-flint fmpq C-library cross-check of Step 5 (~15 s):

     uv run --with python-flint python flint_verify_branchB_xge3.py
