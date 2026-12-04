# Certificates, checkers and Lean proofs: Euclidean prices for tensors and graphs

These are the ancillary files of version 2 of the paper

> Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, version 2, 2026. https://doi.org/10.5281/zenodo.24755187 (concept DOI)

Parts I and II of the paper together assume results of three OpenAI preprints, and Part II also assumes results of two
other preprints. Sections 2.3 and 8.1 of the paper state all these results as hypotheses, (H1)–(H15). Under these
assumptions, Part I shows that a three-tensor with local ranks D, D^a and D^b has asymptotic rank D, over every field,
whenever a² + b² ≤ 4/5 (Theorems A and B), and Part II determines the asymptotic rank of graph tensors for all graphs on
at most six vertices and for the complements of the 7-, 9-, 11-, 13- and 15-cycles (Theorem C). Without any assumption,
Part III shows that the Shannon capacity of the complement of the 7-cycle is at least 35^(1/5) (Theorem 9.1, stated as
Theorem D in the introduction). By computer search, it also shows that the fourth strong powers of the complements of the
7- and 9-cycles have independence numbers 17 and 16 (Theorem 9.2), and that the fifth strong power of the complement of the
9-cycle has no independent set of size 33 of orthant type, which is the shape of Zhu's construction (Theorem 9.3). Theorem
9.2 also shows, by a counting argument (Proposition 9.7), that the fourth strong powers of the complements of all odd
cycles of length at least 11 have independence number 16.

Version 2 adds the complements of the 13- and 15-cycles to Theorem C and extends the Lean formalization so that every
theorem, proposition, lemma and corollary of the paper is formally verified, modulo (H1)–(H15) and three named
computations. The files here are for checking the computations and the proofs, not the results taken from the preprints.

## Contents

The directory `anc/` holds the files. In their Zenodo record, https://doi.org/10.5281/zenodo.24835124 (version 2; concept DOI
10.5281/zenodo.24755184), it is packed as `anc.tar.xz`. `anc/README.txt` lists the subdirectories, and the README of each gives
the commands and requirements. The Zenodo record and the GitHub release v2 also hold a copy of
`anc/lean/FORMALIZATION.md` as `FORMALIZATION.md`.

- `anc/exact/` (Part I, unchanged from version 1): the 46 certificates for Theorems A and B (two for each of the 23 points
  of Table 2) and a stand-alone checker that needs numpy and works in interval arithmetic with outward rounding (854 lines
  of Python, including its four library files). `check_all.sh` runs it on every certificate together with the exact check
  of the coverage lemma, and `check_log.txt` is the log of the final run of the checker on all 46 certificates.
- `anc/graphs/` (Part II): the certificates for Theorem C, checked in exact rational arithmetic, now including the box
  certificates for the complements of the 13- and 15-cycles (Theorem 8.12), and the counterexample of Theorem 8.15 in
  `conjK/`. Two verifiers check the box certificates.
- `anc/shannon/` (Part III): the independent set of Theorem 9.1 (35 vectors in Z_7^5) with a verifier that needs only
  Python, and the programs, logs and certificates of the searches behind Theorems 9.2 and 9.3, including the 71 CNF
  formulas of Theorem 9.3 and the sizes and hashes of their LRAT proofs. All 71 proofs, 139 GB in total, were checked by
  cake_lpr and then deleted. A re-check must therefore first regenerate them with CaDiCaL 3.1.0 (about 21 CPU-hours)
  and then check them (about 2 CPU-hours). Version 2 adds `data/c9_classes.json`, the 35 classes of the 495 profiles
  that the search for the complement of the 9-cycle in Theorem 9.2 works through.
- `anc/lean/` (extended in version 2; version 1 formalized only three elementary parts of Part I): the Lean 4
  formalization, built on Mathlib and summarized in Appendix B of the paper.
  Every theorem, proposition, lemma and corollary of the paper is stated in Lean and proved, modulo (H1)–(H15) and three
  named computations, which enter as named hypotheses, that is, as explicit premises of the statements that use them,
  never as axioms; Theorem 8.3 is hypothesis (H14) itself. The computations are the propositions `ConeCert`, `Search4D`
  and `B45Unsat`, which state what the checkers of Theorems A and B, of Theorem 9.2 and of Theorem 9.3 verify; the
  floating-point interval arithmetic, the search programs and the SAT proofs are not formalized. The box certificates of
  Section 8, the census of graphs on at most six vertices and the independent set of Theorem 9.1 are checked by the Lean
  kernel. Every proved statement depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and the
  development contains no `sorry`, added axiom or `native_decide`. `anc/lean/FORMALIZATION.md` gives the correspondence
  between the results of the paper and the Lean statements, the named hypotheses with their sources, every difference in
  form, and what is not formalized.

## Changes in version 2

- `anc/lean/` (new content): the Lean 4 / Mathlib formalization of every theorem, proposition, lemma and corollary of
  the paper, modulo (H1)–(H15) and three named computations. It includes, and supersedes, version 1's formalization of
  three elementary parts of Part I. A clean build with prebuilt Mathlib completed (6257 jobs, about 87
  CPU-hours). All 114 axiom-check lines report only `propext`, `Classical.choice` and `Quot.sound`, and all 94 proved
  statements are proved by a theorem of exactly their type (the 95th statement, Theorem 8.3, is (H14) itself). The package contains no `sorry`, no added axioms and no `native_decide`.
  `anc/lean/README.md` covers building and checking; `anc/lean/FORMALIZATION.md` gives the correspondence with the paper.
- `anc/graphs/`: the box certificates for the complements of the 13- and 15-cycles (`anc/graphs/cbar/certs/`, 2906 and
  11764 leaves), the extended checkers and an updated `run_all_output.txt`. Both checkers pass on all certificates.
- `anc/shannon/`: adds `data/c9_classes.json` (the 35 classes of the q = 9 profiles used in Theorem 9.2 and in
  `Search4D_q9`, the q = 9 part of the computational hypothesis `Search4D`) and `src/gen_c9_mats.py` (the first q = 9 generation round). `README.txt` also records a
  re-check of the q = 7 and q = 9 matrix lists. The header of `certificates/lrat_certificates.txt` now gives the
  `cake_lpr` memory flags used for each formula.
- `anc/exact/`: unchanged.

## Checking

Run each command from the directory named before it.

```
anc/exact:    bash check_all.sh 8
anc/graphs:   bash run_all.sh
anc/shannon:  python3 -I verify_packings.py
anc/lean:     lake exe cache get; LEAN_NUM_THREADS=8 lake build CapsetPaper CapsetPaper.AllChecks
```

The first two commands need Python 3.9 or later with numpy, and the second also needs sympy. The third needs only Python.
The fourth needs elan, which installs the Lean version pinned in the project (Lean v4.35.0, with Mathlib v4.35.0); its
first step only downloads prebuilt Mathlib files. A clean build of the formalization, with prebuilt Mathlib, took 86.6
CPU-hours; with 8 parallel jobs, expect up to about 105 GB of memory and about 11 hours of
wall-clock time. On machines with less than 128 GB, use `LEAN_NUM_THREADS=4` (about 60 GB). `anc/lean/README.md` lists
the further checks, among them the axiom table, the exact-type check, the scan for forbidden keywords and the statement
hashes. The first two commands use up to 8 processes. The checks of the searches behind Theorems 9.2 and
9.3 need compiled C programs and SAT tools, which `anc/shannon/README.txt` lists with their commands.

## License

The files are licensed under the Apache License 2.0, whose text is in `LICENSE`.
