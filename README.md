# Certificates, checkers and Lean proofs: Euclidean prices for tensors and graphs

These are the ancillary files (version 2.4) of version 6 of the paper

> Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, version 6, 2026. https://doi.org/10.5281/zenodo.25377959 (version 6; concept DOI 10.5281/zenodo.24755187)

Parts I and II use named results of OpenAI preprints, stated in Sections 2.3 and 8.1; Part III uses none. The results
taken from three OpenAI preprints (2026), "Euclidean geometry in the asymptotic spectrum of tensors", "The matrix
multiplication exponent is nine fourths" and "Arithmetic tensor geometry", are stated once, as (H1)–(H12), in Section 2.3
of the paper; Part II and the lower bound of Corollary 7.7 also use (H13), a theorem of the Lean library accompanying the
second of them, stated in Section 8.1. Section 1.6 of the paper says which results use which of them. Part I shows that a
three-tensor with local ranks D, D^a and D^b has asymptotic rank D, over every field, whenever a² + b² ≤ 4/5 (Theorems A
and B). Version 6 of the paper adds the answer to the first question of Zhou's Problem 8.3: the worst asymptotic rank of a
(2m+1)-tensor with local dimensions n is n^(m+Θ(1/m)), with asymptotic constants between 1/8 and 5/16 and the uniform
bound m + 2691/m (Corollary 7.5, Proposition 7.8, Remark 7.9); the sharp order δ² in Liu's theorem on nearly balanced
formats (Theorem 7.4, Corollary 7.7); and a quadratic height principle for prices (Lemma 7.3), with consequences for the
format D × D × D^ε, the corner of the exact-rank region and matrix stabilization (Section 7.7). Part II determines the
asymptotic rank of graph tensors for all graphs on at most six vertices and for the complements of the 7-, 9-, 11-, 13- and
15-cycles (Theorem C), for all but 27 of the 853 connected graphs on seven vertices (Theorem 8.34) and for infinite families
that include the Paley graphs of square order and the line graphs of regular graphs of class one. For a cubic graph X, the
exponent of the graph tensor of its line graph equals 9|V(X)|/4 exactly when X is 3-edge-colourable, and otherwise
9|V(X)|/4 minus it lies within constant factors of the resistance of X, the least number of edges whose deletion leaves a
3-edge-colourable graph (Corollary 8.28); hence, by known gap theorems, approximating the asymptotic rank of graph tensors
with n-dimensional wires within a factor n^(c|E|), for every fixed n ≥ 2 and some constant c > 0, is NP-hard (Corollaries
8.29 and 8.30). The statements about the Ptolemaic relaxation κ_P, the census identities and the certificates use no
external result. Zhou's quadratic mass inequality, Theorem 8.3, is proved in Appendix C; over infinite fields the proof
uses no hypothesis, and over finite fields it uses (H3). Part III shows that the Shannon capacity of the complement of the
7-cycle is at least 35^(1/5) (Theorem 9.1, stated as Theorem D in the introduction). By computer search, it also shows that
the fourth strong powers of the complements of the 7- and 9-cycles have independence numbers 17 and 16 (Theorem 9.2), and
that the fifth strong power of the complement of the 9-cycle has no independent set of size 33 of orthant type, which is
the shape of Zhu's construction (Theorem 9.3).

Version 2.4 of these files keeps every file of version 2.3 except `anc/lean/README.md` and `anc/lean/FORMALIZATION.md`,
which are updated, and adds, in the Lean package (`anc/lean/`, package version 2.4), the folders `CapsetPaper/OAIBridge/`
and `P2Check/`. They derive the named hypotheses H5, H6, H7 and H9 from eight premises that restate nine theorems of
OpenAI's Lean library (github.com/openai/math, `OAI.LinearAlgebra.SpectralBooks`). They also prove that OpenAI's spectral
points are the spectral points of this package. The certificates are unchanged. Most results of the paper are formally
verified in Lean, modulo named hypotheses, which include Theorem 8.3, and three named computations. The new results of
version 6 (its Sections 7.5–7.7), the additions of version 5 (Lemma 8.26 to Remark 8.35 and Appendix C) and the other
results of Section 8.6, except Theorem 8.23 and Corollary 8.24, are not formalized, and the certificates added in version 5
are not checked by Lean. The statement docstrings of the Lean files quote version 4 of the paper, whose theorem-like
numbers versions 5 and 6 keep; `anc/lean/README.md` lists the wording that changed in version 5, and
`anc/lean/FORMALIZATION.md` describes the changes of version 6. The files here are for checking the computations and the
proofs, not the results taken from the preprints.

## Contents

The directory `anc/` holds the files. In their Zenodo record, https://doi.org/10.5281/zenodo.25377958 (version 2.4; concept DOI
10.5281/zenodo.24755184), it is packed as `anc.tar.xz`. `anc/README.txt` lists the subdirectories, and the README of each gives
the commands and requirements. The Zenodo record and the GitHub release v2.4 also hold a copy of
`anc/lean/FORMALIZATION.md` as `FORMALIZATION.md`.

- `anc/exact/` (Part I, unchanged): the 46 certificates for Theorems A and B (two for each of the 23 points of Table 2) and
  a stand-alone checker that needs numpy and works in interval arithmetic with outward rounding. `check_all.sh` runs it on
  every certificate together with the exact check of the coverage lemma, and `check_log.txt` is the log of its final run.
- `anc/graphs/` (Part II, unchanged): the certificates for Theorem C, checked in exact rational arithmetic, including the
  box certificates for the complements of the 13- and 15-cycles (Theorem 8.12), and the counterexample of Theorem 8.15 in
  `conjK/`. Two verifiers check the box certificates. `petersen/` (since version 2.1) holds the exact checks for
  Proposition 8.22 and for two claims of Section 10.2, and `colour/` (since version 2.2) the checks of the computer search
  on cubic graphs of class two in Section 8.6, after Proposition 8.25, and of the constants in its proof. Since version
  2.3: `disc3/`, the box certificates of Corollary 8.7 for the three disconnected graphs K3⊔K2, K3⊔P3 and paw⊔K2 (16 files,
  318 leaves; these graphs are also covered by Corollary 21 of Wang, Cao, Li and Gao), with the cover check and a second,
  independent checker; `census7/`, the census of the 853 connected graphs on seven vertices with their metric identities,
  the partition check and 386 box-certificate files (17,168 leaves) with two checkers (Theorem 8.34, Lemma 8.33,
  Remark 8.35); `thmG/`, the certificates of Theorem 8.31 (whose bound is also Theorem 23 of Wang, Cao, Li and Gao with
  b = 1) and two exact verifiers, with working notes; and `colour/verify_resistance.py`, the checks of the resistance
  computations of Section 8.6.
  `run_all.sh` runs all these checks.
- `anc/shannon/` (Part III, unchanged): the independent set of Theorem 9.1 (35 vectors in Z_7^5) with a verifier that needs
  only Python, and the programs, logs and certificates of the searches behind Theorems 9.2 and 9.3, including the 71 CNF
  formulas of Theorem 9.3 and the sizes and hashes of their LRAT proofs. All 71 proofs, 139 GB in total, were checked by
  cake_lpr and then deleted. A re-check must therefore first regenerate them with CaDiCaL 3.1.0 (about 21 CPU-hours) and
  then check them (about 2 CPU-hours).
- `anc/lean/` (package version 2.4): the Lean 4 formalization, built on Mathlib and summarized in Appendix B of the paper.
  The external results that the paper states as hypotheses and three named computations enter as named hypotheses, that
  is, as explicit premises of the statements that use them, never as axioms; in Lean the named hypotheses also include
  Theorem 8.3 (Zhou's quadratic mass inequality) and the result of Wang, Cao, Li and Gao that version 4 stated as (H15).
  The computations are the propositions
  `ConeCert`, `Search4D` and `B45Unsat`, which state what the checkers of Theorems A and B, of Theorem 9.2 and of Theorem 9.3
  verify. The box certificates of Theorems 8.6 and 8.12, the census of graphs on at most six vertices, the independent
  set of Theorem 9.1 and the search showing that the third strong power of the complement of the 7-cycle has
  independence number 8 are checked by the Lean kernel. Every proved statement depends only on the axioms
  `propext`, `Classical.choice` and `Quot.sound`, and the development contains no `sorry`, added axiom or `native_decide`.
  The folder `anc/lean/certificates/` (since version 2.3) holds copies of `disc3/`, `census7/` and `thmG/` as data with
  their Python checkers; Lean does not check them. The folders `anc/lean/CapsetPaper/OAIBridge/` and `anc/lean/P2Check/`
  (new in version 2.4) hold the bridges for H5, H6, H7 and H9 and their axiom check; the root `CapsetPaper.lean` does not
  import them. `anc/lean/FORMALIZATION.md` gives the correspondence between the results of the paper and the Lean
  statements, the named hypotheses with their sources, every difference in form, and what is not formalized.

## Changes in version 2.4

Version 2.4 keeps every file of version 2.3 except `anc/lean/README.md` and `anc/lean/FORMALIZATION.md`, which are updated
for version 6 of the paper, and adds eleven files in `anc/lean/`: the folder `CapsetPaper/OAIBridge/` (nine modules) and
the folder `P2Check/` (`AxH6.lean` and `AxAll.lean`). They derive the named hypotheses H5, H6, H7 and H9 from eight
premises that restate nine theorems of OpenAI's Lean library (github.com/openai/math, `OAI.LinearAlgebra.SpectralBooks`).
They also prove that OpenAI's spectral points are the spectral points of this package. The certificates are unchanged, and
so are `anc/exact/`, `anc/graphs/` and `anc/shannon/`. The new results of version 6 of the paper (its Sections 7.5–7.7) are
not formalized.

## Checking

Run each command from the directory named before it.

```
anc/exact:    bash check_all.sh 8
anc/graphs:   bash run_all.sh
anc/shannon:  python3 -I verify_packings.py
anc/lean:     lake exe cache get; LEAN_NUM_THREADS=8 lake build CapsetPaper CapsetPaper.AllChecks
anc/lean:     lake build CapsetPaper.OAIBridge.H579; lake env lean P2Check/AxAll.lean
```

The first two commands need Python 3.9 or later with numpy, and the second also needs sympy. The third needs only Python.
The last two need elan, which installs the Lean version pinned in the project (Lean v4.35.0, with Mathlib v4.35.0); the
first step of the fourth only downloads prebuilt Mathlib files. A clean build of version 2 of the formalization, with
prebuilt Mathlib, took 86.6 CPU-hours (the modules added in version 2.2 compile on top of it in under 3 CPU-minutes;
version 2.3 adds no Lean file); with 8 parallel jobs, expect up to about 105 GB of memory and about 11 hours of
wall-clock time. On machines with less than 128 GB, use `LEAN_NUM_THREADS=4` (about 60 GB). The fifth command builds the
bridge modules of version 2.4, which the root `CapsetPaper.lean` does not import, and prints the axioms of the listed
declarations: every one depends only on `propext`, `Classical.choice` and `Quot.sound`. `anc/lean/README.md` lists the
further checks, among them the axiom table, the exact-type check, the scan for forbidden keywords and the statement
hashes, and `anc/lean/certificates/README.md` the checkers of the copied certificates. The first two commands use up to 8
processes. The checks of the searches behind Theorems 9.2 and 9.3 need compiled C programs and SAT tools, which
`anc/shannon/README.txt` lists with their commands.

## License

The files are licensed under the Apache License 2.0, whose text is in `LICENSE`.
