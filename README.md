# Certificates, checkers and Lean proofs: Euclidean prices for tensors and graphs

These are the ancillary files (version 2.3) of version 5 of the paper

> Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, version 5, 2026. https://doi.org/10.5281/zenodo.25166201 (version 5; concept DOI 10.5281/zenodo.24755187)

Every result of the paper about the exponent τ of a graph tensor or about asymptotic rank is, as stated, conditional on
some of the hypotheses (H1)–(H13): (H1)–(H12) are named results of three OpenAI preprints (2026),
"Euclidean geometry in the asymptotic spectrum of tensors", "The matrix multiplication exponent is nine fourths" and "Arithmetic tensor geometry",
stated in Section 2.3 of the paper, and (H13), used only in Part II, is a theorem of the Lean library accompanying the
second of them, stated in Section 8.1. Under these assumptions, Part I shows that a three-tensor with local ranks D, D^a
and D^b has asymptotic rank D, over every field, whenever a² + b² ≤ 4/5 (Theorems A and B), and Part II determines the
asymptotic rank of graph tensors for all graphs on at most six vertices and for the complements of the 7-, 9-, 11-, 13- and
15-cycles (Theorem C), for all but 27 of the 853 connected graphs on seven vertices (Theorem 8.34) and for infinite families
that include the Paley graphs of square order and the line graphs of regular graphs of class one. Under the same assumptions,
for a cubic graph X, the exponent of the graph tensor of its line graph equals 9|V(X)|/4 exactly when X is 3-edge-colourable,
and otherwise 9|V(X)|/4 minus it lies within constant factors of the resistance of X, the least number of edges whose
deletion leaves a 3-edge-colourable graph (Corollary 8.28); hence, by known gap theorems, approximating the asymptotic rank
of graph tensors with n-dimensional wires within a factor n^(c|E|), for every fixed n ≥ 2 and some constant c > 0, is
NP-hard (Corollaries 8.29 and 8.30). The statements about the Ptolemaic relaxation κ_P, the census identities and the certificates
are unconditional. Zhou's quadratic mass inequality (Theorem 8.3), which version 4 assumed as (H14), is Zhou's theorem;
version 5 of the paper gives a complete proof in Appendix C, unconditionally over infinite fields and over every field
assuming (H3). Without any assumption, Part III shows that the Shannon
capacity of the complement of the 7-cycle is at least 35^(1/5) (Theorem 9.1, stated as Theorem D in the introduction). By
computer search, it also shows that the fourth strong powers of the complements of the 7- and 9-cycles have independence
numbers 17 and 16 (Theorem 9.2), and that the fifth strong power of the complement of the 9-cycle has no independent set
of size 33 of orthant type, which is the shape of Zhu's construction (Theorem 9.3).

Version 2.3 of these files adds the certificates of version 5 of the paper, in `anc/graphs/disc3/`, `anc/graphs/census7/`
and `anc/graphs/thmG/`, and the checks in `anc/graphs/colour/verify_resistance.py`, hardens the verifier
`anc/graphs/cbar/r53_verify.py`,
and updates the documentation of the Lean package (package version 2.3), whose Lean files are unchanged. Most results
of the paper are formally verified in Lean, modulo named hypotheses, which include Theorem 8.3, and three named
computations. The additions of version 5 (Lemma 8.26 to Remark 8.35 and Appendix C) and the other results of Section 8.6,
except Theorem 8.23 and Corollary 8.24, are not formalized, and the new certificates are not checked by Lean; the
statement docstrings of the Lean files keep the wording of version 4 of the paper, whose numbering version 5
keeps, and `anc/lean/README.md` lists the wording that changed (quoted below, under Changes in version 2.3). The
files here are for checking the computations and the proofs, not the results taken from the preprints.

## Contents

The directory `anc/` holds the files. In their Zenodo record, https://doi.org/10.5281/zenodo.25166200 (version 2.3; concept DOI
10.5281/zenodo.24755184), it is packed as `anc.tar.xz`. `anc/README.txt` lists the subdirectories, and the README of each gives
the commands and requirements. The Zenodo record and the GitHub release v2.3 also hold a copy of
`anc/lean/FORMALIZATION.md` as `FORMALIZATION.md`.

- `anc/exact/` (Part I, unchanged): the 46 certificates for Theorems A and B (two for each of the 23 points of Table 2) and
  a stand-alone checker that needs numpy and works in interval arithmetic with outward rounding. `check_all.sh` runs it on
  every certificate together with the exact check of the coverage lemma, and `check_log.txt` is the log of its final run.
- `anc/graphs/` (Part II): the certificates for Theorem C, checked in exact rational arithmetic, including the box
  certificates for the complements of the 13- and 15-cycles (Theorem 8.12), and the counterexample of Theorem 8.15 in
  `conjK/`. Two verifiers check the box certificates. `petersen/` (since version 2.1) holds the exact checks for
  Proposition 8.22 and for two claims of Section 10.2, and `colour/` (since version 2.2) the checks of the computer search
  on cubic graphs of class two in Section 8.6, after Proposition 8.25, and of the constants in its proof. New in version 2.3:
  `disc3/`, the box certificates of Corollary 8.7 for the three disconnected graphs K3⊔K2, K3⊔P3 and paw⊔K2 (16 files,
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
- `anc/lean/` (package version 2.3): the Lean 4 formalization, built on Mathlib and summarized in Appendix B of the paper.
  The external results that the paper states as hypotheses and three named computations enter as named hypotheses, that
  is, as explicit premises of the statements that use them, never as axioms; in Lean the named hypotheses also include
  Theorem 8.3 (Zhou's quadratic mass inequality) and the result of Wang, Cao, Li and Gao that version 4 assumed as (H15).
  The computations are the propositions
  `ConeCert`, `Search4D` and `B45Unsat`, which state what the checkers of Theorems A and B, of Theorem 9.2 and of Theorem 9.3
  verify. The box certificates of Theorems 8.6 and 8.12, the census of graphs on at most six vertices, the independent
  set of Theorem 9.1 and the search showing that the third strong power of the complement of the 7-cycle has
  independence number 8 are checked by the Lean kernel. Every proved statement depends only on the axioms
  `propext`, `Classical.choice` and `Quot.sound`, and the development contains no `sorry`, added axiom or `native_decide`.
  The folder `anc/lean/certificates/` (new in version 2.3) holds copies of `disc3/`, `census7/` and `thmG/` as data with
  their Python checkers; Lean does not check them. `anc/lean/FORMALIZATION.md` gives the correspondence between the
  results of the paper and the Lean statements, the named hypotheses with their sources, every difference in form, and
  what is not formalized.

## Changes in version 2.3

- `anc/graphs/`: `disc3/`, `census7/` and `thmG/` (new, see Contents) and `colour/verify_resistance.py` (new). The verifier
  `cbar/r53_verify.py` is hardened: it rejects McCormick rows on a repeated coordinate, which no shipped certificate has,
  and accepts only the row types declared in each file; all certificate trees pass it. `run_all.sh` runs the new checks,
  `README.txt` and `colour/README_colour.txt` describe them, and `run_all_output.txt` is regenerated from one complete run
  on the shipped files, which passed every check.
- `anc/shannon/` and `anc/exact/`: unchanged.
- `anc/lean/`: package version 2.3. Its `README.md` describes this version as follows. In the quotation, paths are
  relative to `anc/lean/`, and "this file" is `anc/lean/README.md`. The keys in the quotation are those of
  `anc/lean/FORMALIZATION.md` (Section 2): [E] is the OpenAI preprint *Euclidean geometry in the asymptotic spectrum of
  tensors*, [A] is the OpenAI preprint *Arithmetic tensor geometry*, and [C] is the OpenAI preprint *Circuit lower bounds
  for Hamiltonian cycle and the permanent*, which version 4 cited as the source of (H9); version 5 takes (H9) from [A]
  instead and cites [C] there only as "see also". `H_star`, `H_zhou` and `H_wclg` are the Lean names of (H4) and of the
  version 4 hypotheses (H14) and (H15).

> **Version 2.3** follows version 5 of the paper.  It changes only this file and `FORMALIZATION.md`, and adds the
> folder `certificates/` with the certificates of version 5 as data with their Python checkers (not checked by Lean;
> see `certificates/README.md`).  All Lean files, including `tools/STATEMENT_HASHES.txt`, are as in version 2.2.
> Version 5 of the paper keeps every number of version 4.  It proves Theorem 8.3 (the named hypothesis H14) on paper
> and replaces H15 by certificates; in Lean both remain named hypotheses.  Its new results (Lemma 8.26 to Remark 8.35,
> and Appendix C) are not formalized (`FORMALIZATION.md` §7).
>
> **Docstrings and version 5.**  The statement docstrings quote version 4 of the paper ("Paper (verbatim)"), in its
> wording and numbering.  The numbering is that of version 5 as well.  The wording changed as follows (version 4 →
> version 5); the Lean statements are unchanged.
> * **(H4)**: "[E, Theorem 3.1, part 2, and its proof] … a spectral point on `J` … `h ≥ 1`" → "[E, Theorem 3.1, part 2]
>   … a spectral point on a set `J` with `|J| ≥ 2` … `h ∈ ℤ`, `h ≥ 1`".  (`H_star` already takes `h : ℕ`, `1 ≤ h`, and is
>   vacuous for `|J| ≤ 1`.)
> * **(H9)**: source "[C, proof of Lemma 2.2], derived there from [E, Proposition 5.2 and Theorem 5.3]" → "[A, Theorem 4.2];
>   see also [C, proof of Lemma 2.2]", where [A] is *Arithmetic tensor geometry* (OpenAI).  The statement is unchanged.
> * **Theorem 8.3 = (H14)**: "for every spectral point `F` on a finite set `V` over any field, `C(d_F) ≤ 1 = δ_F(V)`",
>   assumed as (H14) → "over an infinite field; assuming (H3), over every field", proved in Appendix C.  In Lean it
>   remains the named hypothesis `H_zhou`.
> * **Hypothesis lists**: wherever a version 4 statement lists (H14), the version 5 statement lists (H3) instead, in
>   increasing order; for example Proposition 8.4, "(H1), (H5), (H6) and (H14)" → "(H1), (H3), (H5) and (H6)".  The Lean
>   statements keep `H_zhou`.
> * **(H15)**: no longer a hypothesis of the paper.  Theorem C, "(H1), (H5), (H6) and (H13)–(H15)" → "(H1), (H3), (H5),
>   (H6) and (H13)"; Corollary 8.7 drops "and for the three graphs K3⊔K2, K3⊔P3 and paw⊔K2 also (H15)" and uses the
>   certificates in `certificates/disc3/`.  The Lean statements of Theorem C (`PartII.TheoremC`) and, for the three graphs,
>   Corollary 8.7 keep `H_wclg`.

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
first step only downloads prebuilt Mathlib files. A clean build of version 2 of the formalization, with prebuilt Mathlib, took
86.6 CPU-hours (the modules added in version 2.2 compile on top of it in under 3 CPU-minutes; version 2.3 adds no Lean file);
with 8 parallel jobs, expect up to about 105 GB of memory and about 11 hours of wall-clock time. On machines with less than
128 GB, use `LEAN_NUM_THREADS=4` (about 60 GB). `anc/lean/README.md` lists the further checks, among them the axiom table,
the exact-type check, the scan for forbidden keywords and the statement hashes, and `anc/lean/certificates/README.md` the
checkers of the copied certificates. The first two commands use up to 8 processes. The checks of the searches behind
Theorems 9.2 and 9.3 need compiled C programs and SAT tools, which `anc/shannon/README.txt` lists with their commands.

## License

The files are licensed under the Apache License 2.0, whose text is in `LICENSE`.
