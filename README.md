# Certificates, checkers and Lean proofs: Euclidean prices for tensors and graphs

These are the ancillary files of the paper

> Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, 2026. https://doi.org/10.5281/zenodo.24755188

Parts I and II of the paper together assume results of three OpenAI preprints, and Part II also assumes results of two
other preprints. Sections 2.3 and 8.1 of the paper state all these results as hypotheses. Under these assumptions, Part I shows
that a three-tensor with local ranks D, D^a and D^b has asymptotic rank D, over every field, whenever a² + b² ≤ 4/5
(Theorems A and B), and Part II determines the asymptotic rank of graph tensors for all graphs on at most six vertices
and for the complements of the 7-, 9- and 11-cycles (Theorem C). Without any assumption, Part III shows that the
Shannon capacity of the complement of the 7-cycle is at least 35^(1/5) (Theorem 9.1, stated as Theorem D in the
introduction). By computer search, it also shows that the
fourth strong powers of the complements of the 7- and 9-cycles have independence numbers 17 and 16 (Theorem 9.2),
and that the fifth strong power of the complement of the 9-cycle has no independent set of size 33 of orthant type,
which is the shape of Zhu’s construction (Theorem 9.3). Theorem 9.2 also shows, by a counting argument (Proposition 9.7), that the fourth strong powers of the complements
of all odd cycles of length at least 11 have independence number 16. The files here are for
checking the computations on which the proofs rest, not the results taken from the preprints.

## Contents

The directory `anc/` holds the files. In their Zenodo record, https://doi.org/10.5281/zenodo.24755185, it is packed as
`anc.tar.xz`. `anc/README.txt` lists the
subdirectories, and the README of each gives the commands and requirements.

- `anc/exact/` (Part I): the 46 certificates for Theorems A and B (two for each of the 23 points of Table 2) and a
  stand-alone checker that needs numpy and works in interval arithmetic with outward rounding (854 lines of Python,
  including its four library files).
  `check_all.sh` runs it on every certificate together with the exact check of the coverage lemma, and
  `check_log.txt` is the log of the final run of the checker on all 46 certificates.
- `anc/lean/` (Part I): a Lean 4 formalization of the coverage lemma (Lemma 6.1), the tripod criterion of Section 7.3
  and the derivative range of Lemma 5.2. It is built on Mathlib and described in Appendix B of the paper. Its main
  theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and it contains no `sorry`, added
  axiom or `native_decide`. It builds with Lean v4.35.0 and Mathlib at commit 56a0058.
- `anc/graphs/` (Part II): the certificates for Theorem C, checked in exact rational arithmetic, and the counterexample
  of Theorem 8.14 in `conjK/`. Two verifiers that share no code check the box certificates.
- `anc/shannon/` (Part III): the independent set of Theorem 9.1 (35 vectors in Z_7^5) with a verifier that needs only
  Python, and the programs, logs and certificates of the searches behind Theorems 9.2 and 9.3, including the 71 CNF
  formulas of Theorem 9.3 and the sizes and hashes of their LRAT proofs. All 71 proofs, 139 GB in total, were checked by cake_lpr and then deleted.
  A re-check must therefore first regenerate them with CaDiCaL 3.1.0, which takes about 21 CPU-hours to solve and 2 CPU-hours to check.

## Checking

Run each command from the directory named before it.

```
anc/exact:    bash check_all.sh 8
anc/graphs:   bash run_all.sh
anc/shannon:  python3 -I verify_packings.py
anc/lean:     lake exe cache get; lake build
```

The first two commands need Python 3.9 or later with numpy, and the second also needs sympy. The third needs only
Python. The fourth needs elan, which installs the Lean version pinned in the project. Its first step, `lake exe cache
get`, is optional and only downloads prebuilt Mathlib files. The first two commands use up to 8 processes. The checks of the searches behind Theorems 9.2 and 9.3 need compiled C
programs and SAT tools, which `anc/shannon/README.txt` lists with their commands.

## License

The files are licensed under the Apache License 2.0, whose text is in `LICENSE`.
