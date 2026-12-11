# Certificates, checkers and Lean proofs: Euclidean prices for tensors and graphs

These are the ancillary files (version 2.2) of version 4 of the paper

> Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, version 4, 2026. https://doi.org/10.5281/zenodo.25076552 (version 4; concept DOI 10.5281/zenodo.24755187)

Parts I and II of the paper together assume results of three OpenAI preprints and of the Lean library accompanying one
of them, and Part II also assumes results of two other preprints. Sections 2.3 and 8.1 of the paper state all these results as hypotheses, (H1)–(H15). Under these
assumptions, Part I shows that a three-tensor with local ranks D, D^a and D^b has asymptotic rank D, over every field,
whenever a² + b² ≤ 4/5 (Theorems A and B), and Part II determines the asymptotic rank of graph tensors for all graphs on
at most six vertices and for the complements of the 7-, 9-, 11-, 13- and 15-cycles (Theorem C). Section 8.6, added in version 3 of the paper,
determines it for infinite families that include the Paley graphs of square order and the line graphs of regular graphs
of class one, assuming (H14) and, for odd clique sizes, (H13). New in version 4, Theorem 8.23 shows, without any
assumption, that a graph whose edges are partitioned into t triangles is 3-colourable exactly when its grouping bound,
or its CAT(0) or Ptolemaic relaxation, equals 9t/4, and Corollary 8.24 deduces, assuming (H1), (H5), (H6), (H13) and
(H14), that the exponent of the graph tensor of the line graph of a cubic graph X with n vertices equals 9n/4 exactly
when X is 3-edge-colourable. Without any assumption,
Part III shows that the Shannon capacity of the complement of the 7-cycle is at least 35^(1/5) (Theorem 9.1, stated as
Theorem D in the introduction). By computer search, it also shows that the fourth strong powers of the complements of the
7- and 9-cycles have independence numbers 17 and 16 (Theorem 9.2), and that the fifth strong power of the complement of the
9-cycle has no independent set of size 33 of orthant type, which is the shape of Zhu's construction (Theorem 9.3). Theorem
9.2 also shows, by a counting argument (Proposition 9.7), that the fourth strong powers of the complements of all odd
cycles of length at least 11 have independence number 16.

Version 2.2 of these files adds the Lean statements and proofs of Theorem 8.23 and Corollary 8.24 to the formalization
(package version 2.2) and, in `anc/graphs/colour/`, the checks of the computer search at the end of Section 8.6 and of
the constants in the proof of Proposition 8.25 (if a graph whose edges are partitioned into t triangles is not
3-colourable, its Ptolemaic relaxation is at most 9t/4 − 10^(-6)). Every theorem, proposition, lemma and corollary of
the paper outside
Section 8.6, and Theorem 8.23 and Corollary 8.24 in it, is formally verified, modulo (H1)–(H15) and three named
computations; Proposition 8.25 and the other results of Section 8.6 are not formalized. The files here are for
checking the computations and the proofs, not the results taken from the preprints.

## Contents

The directory `anc/` holds the files. In their Zenodo record, https://doi.org/10.5281/zenodo.25076548 (version 2.2; concept DOI
10.5281/zenodo.24755184), it is packed as `anc.tar.xz`. `anc/README.txt` lists the subdirectories, and the README of each gives
the commands and requirements. The Zenodo record and the GitHub release v2.2 also hold a copy of
`anc/lean/FORMALIZATION.md` as `FORMALIZATION.md`.

- `anc/exact/` (Part I, unchanged from version 1): the 46 certificates for Theorems A and B (two for each of the 23 points
  of Table 2) and a stand-alone checker that needs numpy and works in interval arithmetic with outward rounding (854 lines
  of Python, including its four library files). `check_all.sh` runs it on every certificate together with the exact check
  of the coverage lemma, and `check_log.txt` is the log of the final run of the checker on all 46 certificates.
- `anc/graphs/` (Part II): the certificates for Theorem C, checked in exact rational arithmetic, including the box
  certificates for the complements of the 13- and 15-cycles (Theorem 8.12), and the counterexample of Theorem 8.15 in
  `conjK/`. Two verifiers check the box certificates. `petersen/` (since version 2.1) holds the exact checks for
  Proposition 8.22, for the value L(Λ(X)) = 64/3 stated after it for the other cubic graph X of class two on ten
  vertices, and for two claims of Section 10.2, and `colour/` (new in version 2.2) holds the checks of the computer
  search at the end of Section 8.6 and of the constants in the proof of Proposition 8.25; `run_all.sh` runs these
  checks too.
- `anc/shannon/` (Part III): the independent set of Theorem 9.1 (35 vectors in Z_7^5) with a verifier that needs only
  Python, and the programs, logs and certificates of the searches behind Theorems 9.2 and 9.3, including the 71 CNF
  formulas of Theorem 9.3 and the sizes and hashes of their LRAT proofs. All 71 proofs, 139 GB in total, were checked by
  cake_lpr and then deleted. A re-check must therefore first regenerate them with CaDiCaL 3.1.0 (about 21 CPU-hours)
  and then check them (about 2 CPU-hours). Version 2 adds `data/c9_classes.json`, the 35 classes of the 495 profiles
  that the search for the complement of the 9-cycle in Theorem 9.2 works through.
- `anc/lean/` (package version 2.2, which adds Theorem 8.23 and Corollary 8.24 to version 2.1): the Lean 4
  formalization, built on Mathlib and summarized in Appendix B of the paper.
  Every theorem, proposition, lemma and corollary of the paper outside Section 8.6, and Theorem 8.23 and Corollary 8.24
  in it, is stated in Lean and proved, modulo (H1)–(H15) and three
  named computations, which enter as named hypotheses, that is, as explicit premises of the statements that use them,
  never as axioms; Theorem 8.3 is hypothesis (H14) itself. The computations are the propositions `ConeCert`, `Search4D`
  and `B45Unsat`, which state what the checkers of Theorems A and B, of Theorem 9.2 and of Theorem 9.3 verify; the
  floating-point interval arithmetic, the search programs and the SAT proofs are not formalized. The box certificates of
  Section 8, the census of graphs on at most six vertices and the independent set of Theorem 9.1 are checked by the Lean
  kernel. Every proved statement depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and the
  development contains no `sorry`, added axiom or `native_decide`. `anc/lean/FORMALIZATION.md` gives the correspondence
  between the results of the paper and the Lean statements, the named hypotheses with their sources, every difference in
  form, and what is not formalized.

## Changes in version 2.2

- `anc/lean/`: package version 2.2. It adds the six frozen statements and the eight proof modules of Theorem 8.23 and
  Corollary 8.24 in `CapsetPaper/PartII/Colour/`, registered in the root module, the proof finder, the generators of
  `tools/axioms/` and `tools/STATEMENT_HASHES.txt`, which records the SHA-256 of the new statement file. `AllChecks`
  (120 lines, all with the standard axioms only) and `TypeCheck` (100 of 100 exact) are regenerated, `README.md` and
  `FORMALIZATION.md` (new Section 6) are updated, and all other files are as in version 2.1. The new modules were
  compiled on top of the from-scratch build of version 2, and the checks were rerun.
- `anc/graphs/colour/` (new): `verify_colour.py` checks the maps of the computer search at the end of Section 8.6 for
  the six graphs named there (the Petersen graph, the two Blanuša snarks and the flower snarks J5, J7 and J9) and also
  for the other cubic graph of class two on ten vertices; each of the seven graphs is checked against its definition,
  with the order of its automorphism group, its non-3-edge-colourability and the weights (n+2, n−2, n−2) of the
  stored map. `verify_uniform_gap_constants.py` checks the constants in the proof of Proposition 8.25 in exact
  arithmetic. Both need only the Python standard library.
  `anc/graphs/run_all.sh` requires their output lines, `anc/graphs/README.txt` describes them, and
  `anc/graphs/run_all_output.txt` is regenerated from a complete run.
- `anc/shannon/` and `anc/exact/`: unchanged.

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
first step only downloads prebuilt Mathlib files. A clean build of version 2 of the formalization, with prebuilt Mathlib, took 86.6
CPU-hours (the modules added in version 2.2 compile on top of it in under 3 CPU-minutes); with 8 parallel jobs, expect up to about 105 GB of memory and about 11 hours of
wall-clock time. On machines with less than 128 GB, use `LEAN_NUM_THREADS=4` (about 60 GB). `anc/lean/README.md` lists
the further checks, among them the axiom table, the exact-type check, the scan for forbidden keywords and the statement
hashes. The first two commands use up to 8 processes. The checks of the searches behind Theorems 9.2 and
9.3 need compiled C programs and SAT tools, which `anc/shannon/README.txt` lists with their commands.

## License

The files are licensed under the Apache License 2.0, whose text is in `LICENSE`.
