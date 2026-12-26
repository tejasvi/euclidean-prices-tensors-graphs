# Lean formalization of *Euclidean prices for tensors and graphs*

Version 2.7, December 2026.  This document describes the Lean 4 development that accompanies the paper.

**Version 2.7** is a software release: the paper is unchanged, version 8.  It keeps every file of version 2.6 byte
for byte, except this file, and adds 22 files:
* `CapsetPaper/PartII/V27/`: `GBox.lean` (the leaf checker), `CensusV8.lean` (generated from the census of version
  8 by `gen/gen_census8.py`) and `Main.lean`: Theorem 8.34 (ii) for all 83 box graphs of the census of version 8,
  with no named input (`theorem_8_34_ii_v8`), and Theorem 8.34 (iii) for the 850 graphs of the version 8 lists in
  the form `theorem_8_34_iii_v8_of`, which takes the same four package theorems as arguments as
  `Seven.theorem_8_34_iii_of`;
* `AxiomsCheck/V27Axioms.lean`, `tools/STATEMENT_HASHES_V27.txt` and `tools/check_statements_v27.sh`;
* `gen/count_box8.py`, `gen/gen_census8.py`, `gen/launch/` and `gen/rev1/` (the two versions of the generator of the
  certificate modules), `gen/regen_v27.py`, `GENERATED_V27.sha256`, `GENERATED_V27_UNITS.tsv`;
* `FORMALIZATION_V27.md`, which describes version 2.7 and is authoritative for it, and `record/` (the build record).

Not included: V27/Closed.lean (the closed form of theorem_8_34_iii_v8_of, left for a later package version); the 11,427 generated certificate modules under CapsetPaper/PartII/V27/Box8 are not in git and are rebuilt by gen/regen_v27.py (step 1) or taken from the archive file on Zenodo.  See §3.
For the 24 graphs that versions 7 and 8 add to Theorem 8.34 (ii), the statements below that they are not formalized
describe version 2.6.

**Version 2.6** is a software release: the paper is unchanged, version 8.  It keeps every file of version 2.5 byte
for byte, except this file and `FORMALIZATION.md`, and adds:
* `CapsetPaper/PartII/OddCycle/` (29 modules): Theorem 8.31, without hypotheses and with its computer-assisted part
  (105 transcribed leaf certificates, one hand-written leaf and 88 region certificates, all checked by the kernel),
  Corollary 8.32 with its statement on `τ`, and a proof of (H15);
* `CapsetPaper/PartII/Seven/` (11 hand-written modules and 1,795 generated ones, which ship): Theorem 8.34 **for the census of
  version 5 of the paper** (part (i) for its 752 graphs, part (ii) for its 59 graphs with box certificates, part (iii)
  for 826 graphs), and the subadditivity of `τ` over edge partitions;
* `CapsetPaper/V26/Closed.lean`, which closes the theorems that take package results as arguments and states
  Theorem C and Corollary 8.7 without (H15); `CapsetPaper/V26/All.lean`, which imports `CapsetPaper.V25.All` and
  every module added in 2.6;
* five files in `AxiomsCheck/`, `P2Check/FindProofsV26.lean`, `tools/STATEMENT_HASHES_V26.txt`,
  `tools/check_statements_v26.sh`, `tools/axioms/gen_typecheck_v26.py` and the files it reads and writes,
  `tools/axioms/find_proofs_v26.out` and `tools/axioms/TypeCheckV26.lean`;
* `data/` (the data of the census of version 5, a byte-identical copy of files of `certificates/census7/`), `gen/`
  (the generators of the 1,795 modules) and `GENERATED.sha256`.

With version 2.6, (H15) is proved from (H1), (H5), (H6), (H13) and (H14), so Theorem C and Corollary 8.7 hold in Lean
without it.  Theorem 8.34 is formalized for the census of version 5, not of version 8: version 8 lists 83 graphs in
part (ii) and 850 in part (iii), and the 24 graphs that versions 7 and 8 add are not formalized.  Appendix B of
version 8 says that Theorems 8.31 and 8.34 and Corollary 8.32 are not formalized; the package now goes beyond that
description, and `FORMALIZATION.md` §10 is authoritative for version 2.6.

**Version 2.5** follows version 8 of the paper.  It keeps every file of version 2.4 byte for byte, except this file
and `FORMALIZATION.md`.  It adds 75 Lean files outside `tools/` and six files in `tools/`:
* `CapsetPaper/PartI/QH/` (9 modules): Sections 7.5–7.7, Lemma 7.3 to Proposition 7.11;
* `CapsetPaper/PartII/Zhou/` (4 modules): Theorem 8.3, Zhou's quadratic mass inequality, as Appendix C proves it:
  over infinite fields with no hypothesis, and over every field from (H3).  Appendix C is formalized in part
  (`FORMALIZATION.md` §9.5);
* `CapsetPaper/PartII/Colour/` (5 new modules), `PartII/Clique/`, `PartII/NegType/`, `PartII/Random/` and
  `PartII/LineHard/`: Section 8.6 (Lemma 8.16 to Corollary 8.30, with Corollaries 8.29 and 8.30 as gap-preserving
  reductions), the examples after Corollary 8.21, and Lemmas 8.33 and 8.36;
* `CapsetPaper/PartII/KsDecomp/` (11 modules): Section 8.8, Lemma 8.37 to Theorem 8.48;
* `CapsetPaper/PartIII/Stars/` (13 modules): Section 9.6, Lemma 9.12 to Corollary 9.18;
* `CapsetPaper/V25/Tau.lean`: closed forms of the 16 added statements on `τ`;
* `CapsetPaper/V25/All.lean`, which imports the version 2.4 root and every added module: `lake build
  CapsetPaper.V25.All` builds these and all their dependencies (3,013 modules);
* `AxiomsCheck/`, `QHCheck/`, `ZhouCheck/`: `#print axioms` for the added declarations; `P2Check/FindProofsV25.lean`,
  the proof finder for the 61 added statements;
* `tools/STATEMENT_HASHES_V25.txt`, `tools/check_statements_v25.sh`, `tools/check_forbidden_v25.sh`,
  `tools/axioms/gen_typecheck_v25.py`, and the files it reads and writes, `tools/axioms/find_proofs_v25.out` and
  `tools/axioms/TypeCheckV25.lean`.

The root `CapsetPaper.lean` does not import the added modules, so the root build and its checks (section 7) are
those of version 2.4; `CapsetPaper/V25/All.lean` imports the root and every added module.  The Lean statements that use Theorem 8.3 keep the
premise (H14), which the Lean proof of Theorem 8.3 discharges from (H3).  Version 2.5 does not formalize Theorems
8.31 and 8.34 and Corollary 8.32, Lemmas C.21–C.24, the last sentence of Corollary 8.39, two elementary asymptotic
remarks (in Corollary 7.5 and Lemma C.16), the hardness results that Corollaries 8.29 and 8.30 are combined
with, or remarks and prose beyond those listed in `FORMALIZATION.md` §9, which has the details in the numbering of
version 8.  Two cited theorems enter as named hypotheses: the existence of large sets of Steiner triple systems
[Lu83, Lu84, Teirlinck91], for the Johnson graphs among the examples after Corollary 8.21, and Liu's bound
[Liu26, Theorem 4.1], for the uniform bound in Remark 7.9 (§5.1).

**Census certificates.**  The folder `certificates/` is that of version 2.3.  Its `census7/` holds the census of
graphs on seven vertices of version 5 of the paper (59 graphs with box certificates, 27 left open).  The census of
version 8, with 3 graphs left open instead of 13 in version 7, is in the paper's ancillary files, not in this
package.  In version 2.5 Lean checks neither; version 2.6 checks the certificates of version 5 through their copy
in `data/`.  `certificates/README.md` dates from package 2.3; its statement that the Lean
development is unchanged from package version 2.2 refers to that package.

**Docstrings of version 2.5.**  The docstrings of the added statements of Sections 8.6, 8.7 and 9.6 quote version 7
of the paper, whose numbers version 8 keeps.  Version 8 changes the wording of Lemma 9.12; the Lean statement implies
the new wording (`FORMALIZATION.md` §9.4).  The docstrings of Section 8.8 paraphrase the statements, and the
identifiers (`Lemma_Ks_*`, `Theorem_Ks_*`, …) carry no paper number; the key is in `FORMALIZATION.md` §9.2.
Where version 8 lists (H3) because of Theorem 8.3, the Lean statements take `H_zhou` (H14), as in version 2.4.
The docstrings of hashed files are not updated: those of version 2.4 (for example of `H_zhou` and
`PartII.Theorem_8_3`, which still present Theorem 8.3 as the external hypothesis (H14) over any field) predate version 2.5, and those of
`PartIII/Stars/Defs.lean` quote version 7 (`FORMALIZATION.md` §9.4).

**Version 2.4** follows version 6 of the paper.  It keeps every file of version 2.3 byte for byte, except this file
and `FORMALIZATION.md`, and adds two folders:
* `CapsetPaper/OAIBridge/` derives the named hypotheses H5, H6, H7 and H9 from eight premises that restate nine
  theorems of OpenAI's Lean library (github.com/openai/math, `OAI.LinearAlgebra.SpectralBooks`, read as text at commit
  `92b516ef8e2abf66c3db7aa31438d3010bc7956f`), and proves that OpenAI's spectral points are the spectral points of
  this package;
* `P2Check/` holds the axiom check for these modules.

Build the bridges with `lake build CapsetPaper.OAIBridge.H579`, then run `lake env lean P2Check/AxAll.lean`. Every
declaration listed there depends only on `propext`, `Classical.choice` and `Quot.sound`. The root `CapsetPaper.lean`
does not import the bridges, so the root build and the checks of section 7 are those of version 2.3. The new results
of version 6 of the paper (its Sections 7.5–7.7) are not formalized in version 2.4 (version 2.5 formalizes them).
Details are in `FORMALIZATION.md` §8.

**Version 2.3** follows version 5 of the paper.  It changes only this file and `FORMALIZATION.md`, and adds the
folder `certificates/` with the certificates of version 5 as data with their Python checkers (not checked by Lean;
see `certificates/README.md`).  All Lean files, including `tools/STATEMENT_HASHES.txt`, are as in version 2.2.
Version 5 of the paper keeps every number of version 4.  It proves Theorem 8.3 (the named hypothesis H14) on paper
and replaces H15 by certificates; in Lean versions 2.3 and 2.4 both remain named hypotheses.  Its new results (Lemma
8.26 to Remark 8.35, and Appendix C) are not formalized in version 2.3 (`FORMALIZATION.md` §7; for version 2.5 see
§9 there).

**Docstrings and version 5.**  The statement docstrings quote version 4 of the paper ("Paper (verbatim)"), in its
wording and numbering.  The numbering is that of version 5 as well.  The wording changed as follows (version 4 →
version 5); the Lean statements are unchanged.
* **(H4)**: "[E, Theorem 3.1, part 2, and its proof] … a spectral point on `J` … `h ≥ 1`" → "[E, Theorem 3.1, part 2]
  … a spectral point on a set `J` with `|J| ≥ 2` … `h ∈ ℤ`, `h ≥ 1`".  (`H_star` already takes `h : ℕ`, `1 ≤ h`, and is
  vacuous for `|J| ≤ 1`.)
* **(H9)**: source "[C, proof of Lemma 2.2], derived there from [E, Proposition 5.2 and Theorem 5.3]" → "[A, Theorem 4.2];
  see also [C, proof of Lemma 2.2]", where [A] is *Arithmetic tensor geometry* (OpenAI).  The statement is unchanged.
* **Theorem 8.3 = (H14)**: "for every spectral point `F` on a finite set `V` over any field, `C(d_F) ≤ 1 = δ_F(V)`",
  assumed as (H14) → "over an infinite field; assuming (H3), over every field", proved in Appendix C.  In Lean it
  remains the named hypothesis `H_zhou`.
* **Hypothesis lists**: wherever a version 4 statement lists (H14), the version 5 statement lists (H3) instead, in
  increasing order; for example Proposition 8.4, "(H1), (H5), (H6) and (H14)" → "(H1), (H3), (H5) and (H6)".  The Lean
  statements keep `H_zhou`.
* **(H15)**: no longer a hypothesis of the paper.  Theorem C, "(H1), (H5), (H6) and (H13)–(H15)" → "(H1), (H3), (H5),
  (H6) and (H13)"; Corollary 8.7 drops "and for the three graphs K3⊔K2, K3⊔P3 and paw⊔K2 also (H15)" and uses the
  certificates in `certificates/disc3/`.  The Lean statements of Theorem C (`PartII.TheoremC`) and, for the three graphs,
  Corollary 8.7 keep `H_wclg`.

**Version 2.2** follows version 4 of the paper.  It adds the statements and proofs of Theorem 8.23 and
Corollary 8.24 in `PartII/Colour/`: six frozen statements (`PartII.Theorem_8_23_chain`, `_equiv`, `_gap`,
`PartII.Corollary_8_24_kappaP`, `_tau_lt`, `_tau_iff`) in `Colour/Statements.lean` and their proofs in eight
modules, registered in the root module, the proof finder and the generators of `tools/axioms/`.  The registration
also changed `tools/STATEMENT_HASHES.txt` (the hash of the new statement file) and regenerated
`CapsetPaper/AllChecks.lean` and `tools/axioms/TypeCheck.lean`.  All other files are as in version 2 (version 2.1
changed only `FORMALIZATION.md`).  The new modules were compiled on top
of the from-scratch build of version 2 described below (under 3 CPU-minutes in all), and the axiom and
exact-type checks of §7 were rerun.  The other additions of versions 3 and 4 of the paper are not formalized
(`FORMALIZATION.md` §5 and §6).

**Version 2** follows version 2 of the paper.  Theorem 8.12 and Theorem C now include `C̄₁₃` and
`C̄₁₅` (`τ(C̄₁₃) = 1125/28`, `τ(C̄₁₅) = 867/16`), from new box certificates that check each leaf in
its own kernel theorem; the tree of each `C̄₁₅` certificate file is checked in parts
(`PartII/Box/TreeSplit.lean`).  Proposition 8.10 (`PartII.Proposition_L`) and the evidence for
Conjecture 10.3 (`PartII.Conj_10_3_evidence`) are new statements, both proved.  §8 is renumbered as
in the paper (Proposition 8.10 is new, and the old 8.10–8.14 are 8.11–8.15); the Lean identifiers
keep the version 1 numbers (§6).  The generated files name their generators in `tools/gen/`.

## 1. What is formalized

* **Statements.** Every numbered theorem, proposition, lemma and corollary of Parts I–III of the
  paper, and the in-text facts of Section 9 that the proofs use, is stated as a Lean `Prop`,
  together with the definitions it needs.  Remarks, questions and conjectures are not (§5.3).
  The statement files ("frozen" below) were fixed before the proofs and checked against the
  paper; their SHA-256 sums are in `tools/STATEMENT_HASHES.txt`, and `tools/check_statements.sh`
  compares them.  Each docstring quotes the paper's statement verbatim and
  records every difference of form.  The docstrings date from the statement phase and some still
  say "to be proved"; §7 shows that all statements are proved.  This describes version 2 of the paper.
  Version 2.5 adds 61 statements for later versions, with their SHA-256 sums in
  `tools/STATEMENT_HASHES_V25.txt` (checked by `tools/check_statements_v25.sh`), and states the results of
  Sections 7.5–7.7 and Appendix C directly as theorems (`FORMALIZATION.md` §9).  Version 2.6 adds 10 statements, with
  their sums in `tools/STATEMENT_HASHES_V26.txt` (checked by `tools/check_statements_v26.sh`; `FORMALIZATION.md` §10).
* **External results** enter only as explicit premises of the statements:
  * the fifteen results (H1)–(H15) of three preprints and of three further sources (§2.3, §8.1),
    stated in `CapsetPaper/Hyp/`; version 2.5 proves (H14) and version 2.6 proves (H15) (§5.1);
  * three computational hypotheses (`ConeCert`, `Search4D`, `B45Unsat`), stated in
    `CapsetPaper/CompHyp/`;
  * from version 2.5, two cited theorems: the existence of large sets of Steiner triple systems
    (`PartII.HasLargeSetSTS`), for the Johnson graphs among the examples after Corollary 8.21, and Liu's
    bound (`PartI.QH.H_liu_odd_first`), for the uniform bound in Remark 7.9.
  A statement assumes exactly the hypotheses of its "Assume …" clause (`FORMALIZATION.md` §1), except that
  statements that use Theorem 8.3 take (H14) where the paper, from version 5 on, lists (H3) (§5.1).
* **Classical results are proved, not assumed.** This covers Strassen's duality theorem, the metric
  geometry used from [BH] and other sources, Fekete's limit for the asymptotic rank, the mean width
  of three planar points, and the vertex form of Reshetnyak's majorization theorem (§5.4).  Version 2.5 adds
  further classical results (§5.4).
* **Proofs.** In versions 2–2.4 every statement has a theorem, with one exception by design: Theorem 8.3,
  which *is* hypothesis (H14).  Version 2.5 proves Theorem 8.3: over infinite fields with no hypothesis
  (`PartII.Zhou.zhou_infinite`), and over every field from (H3) (`PartII.Zhou.zhou_of_H_field`; for the
  statement `PartII.Theorem_8_3`, `PartI.QH.partII_theorem_8_3_of_H_field`).  Every added statement has a
  theorem.  Version 2.6 adds 10 statements (`FORMALIZATION.md` §10.2), each with a theorem.
* **Inventory.** `FORMALIZATION.md` has the detailed inventory:
  * the paper-to-Lean key, in the numbering of version 2 of the paper;
  * the named hypotheses with their sources and exact Lean forms;
  * every difference in form between a Lean statement and the paper's;
  * what is not formalized;
  * in §9, the same for versions 7 and 8 of the paper and package 2.5, in the numbering of version 8;
  * in §10, the same for package 2.6.
* **Axioms.** No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` or
  `extern` (`tools/check_forbidden.sh`).  Every theorem listed in `CapsetPaper/AllChecks.lean` depends
  only on `propext`, `Classical.choice` and `Quot.sound`.  Large finite verifications use
  `decide +kernel`, which is checked by the kernel.  For the files added in versions 2.5 and 2.6 see §7
  (`tools/check_forbidden_v25.sh` and the `#print axioms` files).

## 2. Toolchain and pins

| item | value |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` (`lean-toolchain`) |
| Mathlib | tag `v4.35.0` = revision `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lakefile.toml`, `lake-manifest.json`) |
| other dependencies | pinned in `lake-manifest.json` (batteries `66e46918…`, aesop `4a174c49…`, Qq `dce0ad79…`, plausible, LeanSearchClient, importGraph, ProofWidgets, Cli) |
| Lean options | `autoImplicit = false`, `relaxedAutoImplicit = false`, `Elab.async = false` (see `lakefile.toml`) |

Lake prints "repository has local changes" for `mathlib` and `batteries`.  These are file-mode
changes (`100755 → 100644`) of helper scripts in their `scripts/` folders.  No Lean source differs
from the pinned revisions.

## 3. Building and checking

```
lake exe cache get                     # prebuilt Mathlib (recommended; the figures below exclude Mathlib)
LEAN_NUM_THREADS=8 lake build CapsetPaper CapsetPaper.AllChecks
lake build CapsetPaper.AllChecks 2>&1 | python3 tools/axioms/axiom_table.py   # table; exit 1 on any non-standard axiom
lake env lean tools/axioms/TypeCheck.lean 2>&1 | grep 'AUDIT '   # exact-type check: 100 lines AUDIT EXACT
tools/check_forbidden.sh               # no sorry/admit/axiom/native_decide/...
tools/check_statements.sh              # statement files unchanged (tools/STATEMENT_HASHES.txt)
tools/b45/check_b45_export.sh          # B45 export check (§5.2); prints CHECK PASSED: 71/71
```

`LEAN_NUM_THREADS` caps the number of concurrent Lean processes that Lake starts.  Keep a cap: the
largest modules need up to 18.4 GB each, and an uncapped build starts one process per core.
The certificates of `C̄₁₃` and `C̄₁₅` check each leaf, and for `C̄₁₅` each part of the tree, in its
own kernel theorem, which keeps each of their modules under 9 GB.
`lake env lean FILE` elaborates a single file against the built imports.

**Version 2.5.**  After the commands above:

```
LEAN_NUM_THREADS=8 lake build CapsetPaper.V25.All   # the 2.4 root, PartI.Proof.All, every module added in 2.5
                                                    #   and V25.Tau, with their dependencies: 3,013 modules
lake build CapsetPaper.OAIBridge.H579 && lake env lean P2Check/AxAll.lean && lake env lean P2Check/AxH6.lean   # the bridges of version 2.4
lake build CapsetPaper.Metric.Proof.Check CapsetPaper.PartI.Proof.Check CapsetPaper.PartI.Euclid.Check \
  CapsetPaper.PartII.Check CapsetPaper.PartIII.Check CapsetPaper.Tensor.Strassen.Check   # the Check modules of §4
for f in AxiomsCheck/*.lean QHCheck/AxQH.lean ZhouCheck/*.lean; do [ "$f" = AxiomsCheck/V27Axioms.lean ] || lake env lean "$f"; done   # 257 #print axioms lines
                                          #   (AxiomsCheck/V27Axioms.lean is step 3 of version 2.7 below)
                                          #   (in a 2.6 tree, the five files of 2.6 need the 2.6 build below first; then 298)
lake env lean P2Check/FindProofsV25.lean > tools/axioms/find_proofs_v25.out 2>&1
python3 tools/axioms/gen_typecheck_v25.py tools/axioms/find_proofs_v25.out tools/axioms/TypeCheckV25.lean
lake env lean tools/axioms/TypeCheckV25.lean 2>&1 | grep 'AUDIT '   # all 61 lines AUDIT EXACT
tools/check_statements_v25.sh             # the 43 files of both hash lists unchanged
tools/check_forbidden_v25.sh              # every Lean folder, including P2Check/, AxiomsCheck/, QHCheck/, ZhouCheck/, tools/;
                                          #   also sorryAx, unsafe, opaque, set_option debug, csimp, run_cmd, addDecl
```

`CapsetPaper/V25/All.lean` imports the version 2.4 root, `CapsetPaper.PartI.Proof.All`, every added module and
`CapsetPaper.V25.Tau`; building it also checks that the added modules coexist with version 2.4 (no name
collisions).  It does not import `OAIBridge/`, `CapsetPaper.AllChecks`, the six `Check` modules or the check
files outside `CapsetPaper/`; the other commands above build or run them.  `P2Check/FindProofsV25.lean` and
`tools/axioms/TypeCheckV25.lean` import it.  The package ships
`tools/axioms/find_proofs_v25.out` and `tools/axioms/TypeCheckV25.lean`, the outputs of the fifth and sixth
commands.  `CapsetPaper/V25/Tau.lean` imports `PartII/Prop82.lean` and `PartII/Prop84.lean`, so the added modules need the
box certificates of Part II.

**Measured clean build of version 2.5**: 3,046 modules, each compiled by a single-threaded `lean` process with at
most 48 in parallel, in 1 h 47 min of wall-clock time and about 82 core-hours of CPU time; the largest module
needed 17.8 GiB of memory.  The 3,046 modules are every Lean file of the package except `V25/All.lean`,
`tools/axioms/TypeCheckV25.lean` and the two version 2.4 tool scripts `tools/axioms/FindProofs.lean` and
`tools/b45/export_b45.lean`, plus an unshipped module with the same imports as `V25/All.lean` (and an earlier
form of `P2Check/FindProofsV25.lean` that imported it).  `V25/All.lean`, the final `P2Check/FindProofsV25.lean`
and `tools/axioms/TypeCheckV25.lean` were then compiled on top of that build, with no error.
`tools/README.md` is that of version 2.4; the tool files added in version 2.5 are described here and in their
headers.

**Version 2.6.**  After the commands above:

```
LEAN_NUM_THREADS=8 lake build CapsetPaper.V26.All   # the closure of V25.All and every module added in 2.6
for f in OddCycleAxioms IntegrationShape SevenAxioms SevenIntegrationShape V26ClosedAxioms; do
  lake env lean "AxiomsCheck/$f.lean"; done   # 41 #print axioms lines
lake env lean P2Check/FindProofsV26.lean > tools/axioms/find_proofs_v26.out 2>&1
python3 tools/axioms/gen_typecheck_v26.py tools/axioms/find_proofs_v26.out tools/axioms/TypeCheckV26.lean
lake env lean tools/axioms/TypeCheckV26.lean 2>&1 | grep 'AUDIT '   # all 10 lines AUDIT EXACT
tools/check_statements_v26.sh             # the 48 files of the three hash lists unchanged
tools/check_forbidden_v25.sh              # every Lean folder; data/ and gen/ contain no Lean file
# reproduction check of the 1,795 generated modules: regenerate them from data/ in a copy of the package
# without them (and without .lake), then compare with GENERATED.sha256
mkdir ../regen-check
tar --exclude=./.lake -X <(awk '{print $2}' GENERATED.sha256) -cf - . | tar -xf - -C ../regen-check
(cd ../regen-check && python3 -B gen/run_gen.py . && sha256sum -c --quiet GENERATED.sha256)
```

The 1,795 generated modules of `CapsetPaper/PartII/Seven/` ship with the package, like the generated certificate
modules of Part II of earlier versions, and `GENERATED.sha256` lists their SHA-256 sums.  `gen/run_gen.py` (with
`gen/gen_box7.py` and `gen/gen_box_lib.py`; Python standard library only) writes them from `data/`.  Running it is a
reproduction check, not a step of the build: the last three commands regenerate the modules in a copy of the
package without them and compare the result with `GENERATED.sha256`.  `run_gen.py` also writes a dependency list
`DEPS.txt` at the root of that copy, which the package does not use.  The build of version 2.6 regenerated all
1,795 modules, and they matched byte for byte.  The package ships `tools/axioms/find_proofs_v26.out` and
`tools/axioms/TypeCheckV26.lean`, the outputs of the third and fourth commands.
`CapsetPaper/V26/All.lean` imports `CapsetPaper.V25.All`, every hand-written module added in 2.6 and
`CapsetPaper.V26.Closed`; `P2Check/FindProofsV26.lean` and `tools/axioms/TypeCheckV26.lean` import it.  Like
`V25/All.lean`, it does not import `OAIBridge/`, `CapsetPaper.AllChecks`, the six `Check` modules or the check files
outside `CapsetPaper/`; the other commands of this section build or run them.

**Version 2.7.**  After the commands above:

0. Get the folder graphs/census7 of the version 8 ancillary files of the paper.
1. Run regen_v27.py on a tree without CapsetPaper/PartII/V27/Box8 (the script refuses to start if any target module
   exists): `python3 gen/regen_v27.py --data <path>/graphs/census7 --jobs 3` writes the 11,427 certificate modules
   under CapsetPaper/PartII/V27/Box8 (about 2.6 GB) and must end with
   "regen_v27: 11428 files match GENERATED_V27.sha256, 0 do not".
2. `lake build CapsetPaper.PartII.V27.Main` (the recorded build took about 333 core-hours).
3. `lake env lean AxiomsCheck/V27Axioms.lean` (prints the axioms; the expected output is record/V27Axioms_output.txt).

`tools/check_statements_v27.sh` checks the 50 files of the four statement hash lists.  The commands of step 1 were
run end to end on a release-like tree on 2026-12-26: 11,428 of 11,428 files matched `GENERATED_V27.sha256`, in
28 minutes with 3 parallel runs, at most 4.0 GB of memory per run.  `gen/regen_v27.py` runs, for each module, the
generator version that made it in the recorded build (`GENERATED_V27_UNITS.tsv`), with the version 2.6 helpers
`gen/run_gen.py` and `gen/gen_box_lib.py`, and then checks every hash.  The same modules, regenerated and checked,
are in `lean27_generated_modules_20261226.tar.zst` on the Zenodo software record; extract it in the project root instead of step 1, then
check them with `sha256sum -c --quiet GENERATED_V27.sha256`.  `AxiomsCheck/V27Axioms.lean` is left out of the loop
over `AxiomsCheck/` above, because it needs these modules.

**Measured clean build of version 2.6**: 4,890 modules, each compiled by a single-threaded `lean` process with at
most 48 in parallel: every Lean file of the package except the two version 2.4 tool scripts
(`tools/axioms/FindProofs.lean`, `tools/b45/export_b45.lean`) and `tools/axioms/TypeCheckV26.lean`.  Result:
all 4,890 compiled without error, in three passes on a shared machine (with at most 48, then 32, then 10 processes in
parallel; eleven modules stopped by an out-of-memory kill in the first pass were compiled again), in about 5 h 9 min of
wall-clock time in total and about 83 core-hours of CPU time; the largest module needed 17.8 GiB of memory.

**Measured clean build of version 2**:
* Setup: a fresh copy of this directory, with Mathlib prebuilt in `.lake/packages`; `lake build`
  of `CapsetPaper` and the six `Check` modules of §4, at `nice 19`, on a shared machine; then, in
  the same tree, the regeneration and build of `CapsetPaper.AllChecks` and the exact-type check
  of §7.
* Result: success, "Build completed successfully (6257 jobs)", exit 0.
* The build ran in two parts in the same tree: 2 h 45 min 31 s with `LEAN_NUM_THREADS=8`, then,
  after a restart with `LEAN_NUM_THREADS=16`, 4 h 9 min 35 s; Lake reused the modules already
  built and rebuilt the 8 that were in progress.
* CPU time: 86.6 CPU-hours (311,834 s user plus system, both parts).  With `LEAN_NUM_THREADS=8`
  throughout, expect about 11 hours of wall-clock time.
* Memory (sampled once a minute): at most 105.5 GB resident in total at 8 jobs, in the first
  15 minutes, while the largest certificate modules of version 1 ran, and 75.0 GB at 16 jobs.  The
  largest single process used 18.4 GB.
* All 120 lines of `AllChecks` are standard, and `tools/axioms/axiom_table.py` reports PASS.
* On machines with less than 128 GB of memory, use `LEAN_NUM_THREADS=4` (about 60 GB).
* The build directory takes about 12 GB.

Most of the time goes to the certificate modules of Part II: 2,758 generated data modules
(`PartII/Box/Data/`, `PartII/Data/`; among them 87 for `C̄₁₁`, 87 for `C̄₁₃`, 310 for `C̄₁₅` and
2,061 for `K₁ ∨ (K₃ ⊔ K₂)`) plus the hand-written `PartII/Data/IdCertsUnion.lean`.  Their
certificates are checked by `decide +kernel`.  The other modules are handwritten (about 190 files,
41k lines, plus the nine files of `PartII/Colour/`).  `CapsetPaper/` had 2,958 Lean files in version 2.2;
version 2.4 adds 9 (`OAIBridge/`) and version 2.5 adds 61 handwritten modules (about 42k lines), for 3,028.

`tools/` holds what is needed to reproduce the generated parts and to run the checks (see
`tools/README.md`):
* the axiom-check scripts;
* the `B45Unsat` export check;
* the generators of the Lean data of Parts I–III (ConeCert constants, Part II census and box
  certificates, Part III enumerations).

The ancillary directory is taken from the environment variable `ANC`.  The headers of the
generated files name their generators in `tools/gen/`, which print these headers themselves, so
regenerating `PartII/Data/` (22 files) or a box-certificate directory with them reproduces the
committed files byte for byte.

## 4. Layout (`CapsetPaper/`)

| path | content |
|---|---|
| `Tensor/` | tensors, restriction, `⊕`, `⊗`, unit tensors, grouping, ranks, asymptotic rank; `Tensor/Strassen/`: Strassen's duality theorem |
| `Spectral/` | spectral points (`Point.lean`, statement `StrassenDuality`), spectral spaces (`Space.lean`), mean-width statement |
| `Metric/` | geodesic, CAT(0)/CAT(1), cones, directions, ultralimits, Fermat–Weber, mean width; `Library.lean` (21 statements) and `CAT0.lean` (`CAT0_iff_comparison`): the classical statements; `Metric/Proof/`: their proofs (index `Metric/Proof/All.lean`) |
| `Hyp/` | the hypotheses (H1)–(H12) (`PartI.lean`) and (H13)–(H15) (`PartII.lean`) |
| `CompHyp/` | the computational hypotheses `ConeCert`, `Search4D`, `B45Unsat` |
| `PartI/` | `Defs.lean`, `Statements.lean` (frozen); proofs in `PartI/Euclid/` and `PartI/Proof/` |
| `PartII/` | `Defs.lean`, `Statements.lean`, `PropLStatement.lean`, `Conj103.lean`, `Colour/Statements.lean` (frozen statements); proofs in `PartII/*.lean` and `PartII/Maj/` (polygon majorization); certificate data in `PartII/Data/`, `PartII/Box/Data/` |
| `PartIII/` | `Defs.lean`, `Statements.lean`, `CountMatrix.lean`, `GoodboxCnf.lean`, `Dimacs.lean` (frozen); proofs in `PartIII/Proofs/` |
| `OAIBridge/` | version 2.4: the bridges for (H5), (H6), (H7), (H9) (`FORMALIZATION.md` §8) |
| `PartI/QH/` | version 2.5: Sections 7.5–7.7; `NoZhou.lean`: the versions without (H14) and the Part II instances |
| `PartII/Zhou/` | version 2.5: Appendix C and Theorem 8.3 |
| `PartII/Colour/` (new modules), `PartII/Clique/`, `PartII/NegType/`, `PartII/Random/`, `PartII/LineHard/` | version 2.5: Section 8.6, Lemmas 8.33 and 8.36; statements in `Colour/ResistanceDefs.lean` and `Defs.lean` of each folder |
| `PartII/KsDecomp/` | version 2.5: Section 8.8; statements in `Defs.lean` and `PtolemyJ73Defs.lean` |
| `PartIII/Stars/` | version 2.5: Section 9.6; statements in `Defs.lean`, `ChainDefs.lean`, `ZhuDefs.lean` |
| `V25/Tau.lean`, `V25/All.lean` | version 2.5: the closed theorems `*_tau`; the module that imports the version 2.4 root and every added module |
| `PartII/OddCycle/` | version 2.6: Theorem 8.31, Corollary 8.32 and the proof of (H15); statements in `Defs.lean`; certificates in `Certs/` and `Regions.lean` |
| `PartII/Seven/` | version 2.6: Theorem 8.34 for the census of version 5; statements in `Main.lean`, `Full.lean` and the generated `Census.lean`; 1,795 generated modules (`Census`, `IdCerts*`, `AllCerts`, `Box7/`, `PartIIU`, `PartIIW`, `PartIIC`, `DegTwo`, `Subadd7`, `CBar7`) |
| `V26/Closed.lean`, `V26/All.lean` | version 2.6: the closed theorems and the statements without (H15); the module that imports `V25/All.lean` and every module added in 2.6 |
| `PartII/V27/` | version 2.7: Theorem 8.34 (ii) and (iii) for the census of version 8; statements in `Main.lean` and the generated `CensusV8.lean`; leaf checker `GBox.lean`; 11,427 generated modules in `Box8/`, not shipped in the tree (§3) |
| `Staircase.lean`, `TreeCriterion.lean`, `HarmonicMean.lean` | Stage 1: Lemma 6.1's staircase, the §7.3 criterion, the derivative range of Lemma 5.2 |
| `Statements.lean` | index of the statements and hypotheses of version 2.2 (the added statements are listed in `FORMALIZATION.md` §9) |
| `AllChecks.lean` | axiom check (not imported by the root; generated by `tools/axioms/gen_allchecks.py`) |

The project root contains `CapsetPaper/`, `CapsetPaper.lean`, `lakefile.toml`,
`lake-manifest.json`, `lean-toolchain`, `README.md`, `FORMALIZATION.md`, `tools/` (§3,
`tools/README.md`), `certificates/` (§5.3), `P2Check/` (versions 2.4–2.6), from version 2.5
`AxiomsCheck/`, `QHCheck/` and `ZhouCheck/`, and from version 2.6 `data/`, `gen/` and `GENERATED.sha256` (§3).

Further check files contain more `#print axioms` lines, including auxiliary lemmas:
* `Metric/Proof/Check.lean`: 23 lines, the 22 metric statements and `MeanWidthThreePoints`;
* `PartI/Proof/Check.lean`: 23 lines, the Part I statements proved in `PartI/Proof/`,
  `theoremA`/`theoremB`, the §6.1 assembly and the reusable tools;
* `PartI/Euclid/Check.lean`, `PartII/Check.lean`, `PartIII/Check.lean`,
  `Tensor/Strassen/Check.lean`;
* version 2.5: `AxiomsCheck/` (10 files), `QHCheck/AxQH.lean`, `ZhouCheck/AxZhou.lean` and
  `ZhouCheck/AxNoZhou.lean` (§7);
* version 2.6: five more files in `AxiomsCheck/` (§7);
* version 2.7: `AxiomsCheck/V27Axioms.lean` (§7).

## 5. Trust base

Beyond Lean's kernel and Mathlib, a proof in this development relies on the hypotheses in the
premises of its statement, and nothing else.

### 5.1 Named hypotheses (H1)–(H15)

The fifteen external results are `Prop`s in `Hyp/PartI.lean` (H1–H12, stated in §2.3 of the
paper) and `Hyp/PartII.lean` (H13–H15, §8.1 of versions 2–4).  Version 5 of the paper proves (H14), as Theorem 8.3,
and no longer uses (H15); in Lean versions 2.3 and 2.4 both remain named hypotheses (see above and
`FORMALIZATION.md` §7).  Version 2.5 proves (H14): `PartII.Zhou.zhou_infinite` over infinite fields with no
hypothesis, and `PartII.Zhou.zhou_of_H_field` from (H3) over every field.  The statements that use Theorem 8.3
still take `H_zhou` as a premise; they reach the paper's form, with (H3), only through these theorems
(`PartI.QH.partII_elim_H_zhou`, and the instances in `PartI/QH/NoZhou.lean`; `FORMALIZATION.md` §9.3).  (H15)
remains a named hypothesis of Theorem C and of Corollary 8.7 for the three disconnected graphs.  Version 2.6
proves (H15): `PartII.theorem_H15_discharge` derives it from (H1), (H5), (H6), (H13) and (H14), and
`PartII.TheoremC_noH15` and `PartII.Corollary_8_7_noH15` state Theorem C and Corollary 8.7 without it
(`FORMALIZATION.md` §10.3).

Version 2.5 adds two named hypotheses for cited theorems, and further premises (`FORMALIZATION.md` §9.3):
* `PartII.HasLargeSetSTS v`: the existence of a large set of Steiner triple systems of order `v`
  [Lu83, Lu84, Teirlinck91], for the Johnson graphs among the examples after Corollary 8.21;
* `PartI.QH.H_liu_odd_first`: Liu's first bound `σ_{2m+1}(K) ≤ m + 3/7` [Liu26, Theorem 4.1], for the uniform
  bound in Remark 7.9;
* the statements `PartII.Proposition_8_2` and `PartII.Proposition_8_4`, premises of the theorems `*_tau_of`, which
  `CapsetPaper/V25/Tau.lean` discharges with the package's proofs.

Remark 8.19 assumes `τ(G) ≤ SDP(G)` for its expander bound, and so does `PartII.Remark_8_19`.

For (H5), (H6), (H7) and (H9), version 2.4 also derives these `Prop`s from restated theorems of OpenAI's Lean library
(`CapsetPaper/OAIBridge/`, `FORMALIZATION.md` §8).
`FORMALIZATION.md` §2 lists each with its source and exact Lean form, and §3 lists every difference in form.  Where the paper uses (H1), (H3) or
(H10) over the algebraic closure (Lemma 5.2, Theorems A and B, and in version 2.5 the results of Sections
7.5–7.7), the statements take
`H_calc (AlgebraicClosure k)`, `H_field k (AlgebraicClosure k)` and
`H_tripod (AlgebraicClosure k)`.  (H12) is stated, but no formalized statement uses it.

### 5.2 Computational hypotheses

Each is a precise mathematical statement of what an ancillary program verifies.  For `Search4D` and
`B45Unsat` it is exactly the program's output.  For `ConeCert`, the pointwise statement over the
exact reals follows from the checker's box verification modulo the trusted items listed below.
The programs and certificates are in the paper's ancillary directory `anc/`; they are not
reproduced in Lean.
Version 2.5 adds no computational hypothesis: the finite checks of the added results are checked by the
kernel with `decide` (`FORMALIZATION.md` §9.7).

* **`ConeCert`** (`CompHyp/ConeCert.lean`; premise of Theorems A and B).
  * Statement: for each of the 23 points of Table 2, with the verified weights `(1, â, b̂)`, and
    for both charts, every parameter point `(θ₁₂, θ₂₃, θ₁₃, σ, ν)` of the domain is *certified*:
    it is infeasible by the first-variation test, or it satisfies the `D*`/distance bound, or it
    has a side certificate on one of the three sides at one of the listed link positions against
    every adversary datum.
  * Domain: `θᵢⱼ ∈ [θᵢⱼ^min, π]` (with `θ^min` as in §6.1, computed from `â, b̂`) and
    `σ, ν ∈ [0, 1]`, with `r₂ = 1 − σ` and `r₃ = σ`.
  * Charts: F with `r₁ = ν`; B with `r₁ = 1/ν`, written as excesses over `r₁`, so that `ν = 0`
    is included.
  * Weights: `â, b̂` are the smallest IEEE doubles that are at least the Table 2 decimals
    (`certTable`).  Theorem B's rectangles use the decimals `(a, b) ≤ (â, b̂)`.
  * The checker verifies *boxes*, in floating-point interval arithmetic with outward rounding.
    `ConeCert` is pointwise and uses exact reals.  It is implied, modulo the trusted items below,
    by a PASS run of `anc/exact/check_cert.py` on all 46 certificates
    `anc/exact/certificates/p0p<A>_0p<B>_<C>.cert.xz`:
    * the checker uses `checklib.py`, `cert.py`, `ia.py` and `dualn.py`;
    * the run is `check_all.sh`, logged in `check_log.txt`;
    * `README.txt` records all 46 PASS and 33,409,769 leaves.
  * Trusted items (the module docstring tabulates the correspondence with the checker):
    * floating-point soundness of `ia.py`/`dualn.py`: outward widening by `4e-15` relative plus
      `1e-300` absolute per operation, and by `1e-13` relative plus `1e-15` absolute for `cos`,
      `sin` and `arccos`, *assuming the platform library is that accurate*;
    * the tree traversal (the leaves tile the domain) and the per-certificate SHA-256 check of
      the four library files;
    * the mathematics used inside the checker (formalizable; listed in the docstring).
  * Lean consumer: `PartI.coneInequality_of_coneCert` (`PartI/Proof/ConeIneq.lean`) derives the
    cone inequality (9) for `(1, â, b̂)` at each point.  It uses `ConeCert`, Proposition 5.5,
    Lemmas 5.1 and 5.2, and the normalization `PartI.Euclid.certified_radii`.
* **`Search4D`** (`CompHyp/Search4D.lean`, objects in `PartIII/CountMatrix.lean`; premise of the
  cases `q = 7, 9` of Theorem 9.2 and of the in-text bound on `α₅`).
  * Statement: for `q = 7, N = 18` (10 class pairs) and `q = 9, N = 17` (630 class pairs), no
    canonical count matrix admits a normalized completion.
  * Established by the C programs in `anc/shannon/src/`:
    * first level: `cntcanonE.c`, `cntcanonq.c`, with independent re-enumerations
      `verify_mats.py`, `verify_matsq.py`, `verify_rows.c`;
    * second level: `sub18f.c`, `subq.c`.
  * Logs: `anc/shannon/logs/c7bar_4d/run_w*.txt` (1,456,271 matrices, `sat=0`) and
    `logs/c9bar_4d/chunk_audit.txt` (12,744,052 matrices, `sat=0`).
  * The matrix lists are not shipped; their md5 sums are in `anc/shannon/README.txt`.
  * The list of the 35 class representatives for `q = 9` is embedded in `CompHyp/Search4D.lean`.
    Its source file is `anc/shannon/data/c9_classes.json` (SHA-256 `620f4992…`), and
    `tools/gen/partIII/gen_reps9.py` checks it.
* **`B45Unsat`** (`CompHyp/B45.lean`; premise of Theorem 9.3 and of the "only if" of
  Corollary 9.4).
  * Statement: each of the 71 CNF formulas `goodboxCnf 4 5 case fix` is unsatisfiable.
    `goodboxCnf` (`PartIII/GoodboxCnf.lean`) is a line-by-line Lean copy of
    `anc/shannon/src/goodbox_mu2.py`, including PySAT's totalizer.
  * Established by CaDiCaL 3.1.0 LRAT proofs, checked by the verified checker `cake_lpr`
    (`anc/shannon/certificates/lrat_certificates.txt`: all 71 `s VERIFIED UNSAT`).
  * **Export check:** `tools/b45/export_b45.lean` writes `Cnf.toDimacs` of the 71 Lean formulas
    by compiled evaluation. `tools/b45/check_b45_export.sh` compares their SHA-256 with the hashes
    in `lrat_certificates.txt` and with the files in `certificates/b45_cnfs.tar.xz`: 71/71
    identical (re-run from `tools/`).  This identity is established outside the kernel
    (compiled `#eval` plus SHA-256), like the hashes that tie the files to the `cake_lpr` runs.

### 5.3 Not formalized

See `FORMALIZATION.md` §4: remarks other than Remark 9.8, Observation 10.1, the conjectures
(for Conjecture 10.3 only the evidence is formalized), the questions, run statistics, and the
internals of the three computations.  In versions 2.2–2.4 Theorem 8.3 is (H14) and is assumed (version 5 proves
it on paper, in Appendix C); version 2.5 proves it.  The additions of versions 3–8 are listed in
`FORMALIZATION.md` §5–§9.  In version 2.5 the following are not formalized (`FORMALIZATION.md` §9.5):
* Theorems 8.31 and 8.34 and Corollary 8.32, whose certificates are checked only by the programs in the paper's
  ancillary files, and Remark 8.35;
* for Corollaries 8.29 and 8.30, the hardness results they are combined with ([AOTW14], [Petrank94]) and the model
  of computation (the gap-preserving reductions are formalized);
* Lemmas C.21–C.24, which Lean replaces by direct coordinate computations, parts of Lemmas C.3 and C.4, and the
  parts of Lemma C.11, Proposition C.14 and Lemmas C.25, C.28 and C.33 that the proofs of Theorem C.31 and
  Corollary C.34 do not use;
* the last sentence of Corollary 8.39 (that the strictness hypothesis of Theorem 8.38 cannot be weakened to
  ordinary negative type), and two elementary asymptotic remarks, in Corollary 7.5 and Lemma C.16;
* remarks and prose other than those listed in `FORMALIZATION.md` §9.2;
* the two cited theorems that enter as named hypotheses (§5.1);
* the certificates in `certificates/`: those of version 5 (see the top of this file), not checked by Lean.

In version 2.6, Theorems 8.31 and 8.34 and Corollary 8.32 are formalized, Theorem 8.34 for the census of version 5,
and Lean checks the certificates of version 5 for these results: those of `census7/` through their copy in `data/`,
and those of `thmG/` and of `K₃ ⊔ K₂` in `disc3/` that the proof of Theorem 8.31 uses (105 leaves from 12 of the 16
files of `thmG/`), transcribed into that proof.  Not formalized are
the 24 graphs that versions 7 and 8 add to Theorem 8.34 (ii), with the corresponding graphs of part (iii),
Remark 8.35, and the completeness of the census, which the ancillary verifier checks (`FORMALIZATION.md` §10.5).

### 5.4 Classical results proved (not assumed)

* **Strassen's duality theorem**: `R̃(T) = max_F F(T)` over every field (`StrassenDuality`,
  proved as `strassenDuality` in `Tensor/Strassen/`).
* **Fekete's lemma** for the asymptotic rank: `R(T^{⊗m})^{1/m} → R̃(T)`
  (`Tensor.AsymptoticRankIsLimit`, `Tensor/AsymptoticRank.lean`).
* **Mean width** of three points of the plane = half the perimeter, by the Gaussian computation
  (`MeanWidthThreePoints`, `Metric/Proof/MeanWidth3.lean`).
* **Metric geometry** (`Metric/Library.lean` and `Metric/CAT0.lean`, proofs in `Metric/Proof/`):
  * CN ⇔ triangle comparison [BH, Ex. II.1.9(1)] (`CAT0_iff_comparison`);
  * CAT(0) spaces are uniquely geodesic [BH II.1.4];
  * projections onto complete convex sets exist and are 1-Lipschitz [BH II.2.4];
  * the angle triangle inequality [BH I.1.14] and strict angles [BH II.3.1];
  * the first variation formula [BH II.3.6];
  * the completed space of directions exists and is CAT(1) [BH II.3.18–19];
  * CAT(1) geodesics and angle comparison [BH II.1.4, II.1.7];
  * Euclidean cones exist [BH I.5.6] and Berestovskii's theorem [BH II.3.14];
  * cone sectors and antipodal points (§2.4);
  * ultralimits exist and are complete and geodesic [BH I.5.50, I.5.53];
  * CAT(0) ⇒ Ptolemaic [FLS07];
  * the Berg–Nikolaev inequality [BN08];
  * Stewart comparison and the book rows (Definition 8.13);
  * ℝ-trees are CAT(0) [BH II.1.15];
  * ℓ₂ products of CAT(0) spaces are CAT(0) [BH II.1.16].
* **Polygon majorization** (vertex form of Reshetnyak's majorization theorem): every closed polygon
  in a CAT(0) space is majorized by a convex planar polygon with the same side lengths
  (`PartII.PolygonMaj`, statement in `PartII/Prop104.lean`).  Proved as
  `PartII.Maj.polygon_majorization` in `PartII/Maj/`, by a planar merge algorithm; it is the
  input of Proposition 10.4.
* `TauSpec` (`Tensor/Graph.lean`): `R̃(T(G,n)) = n^{τ(G)}` for every `n ≥ 2`, the paper's
  "Its asymptotic rank is `n^{τ(G)}`" (`tauSpec`, `Tensor/GraphLemmas.lean`).
* **Proved along the way:**
  * the flattening bound `rank(T_A) ≤ R̃(T)` for every set `A` of parties, in particular
    `r_j(T) ≤ R̃(T)` (`PartI.flatRank_le_asymptoticRank`, `PartI.localRank_le_asymptoticRank'`,
    `PartI/Proof/Flattening.lean`);
  * spectral points pull back along surjective placements (`PartI.pullbackPoint`);
  * prices are Lipschitz in the placement, from (H1)'s moving-indices clause
    (`PartI.price_move_le`);
  * every tensor is restriction-equivalent to a concise one;
  * generic tensors are concise;
  * weighted Fermat points lie in the convex hull (Lemma 3.1);
  * Euclidean spaces and rescaled Hadamard spaces are Hadamard.
* **Added in version 2.5** (`FORMALIZATION.md` §9.6):
  * Zhou's quadratic mass inequality and `τ(K_N) ≤ N²/4` over infinite fields (Theorem 8.3);
  * the CAT(0) variance inequality (`PartI.QH.cat0_variance`);
  * [FMS18, Theorem 7(iii)]: vertex resistance equals resistance for subcubic graphs;
  * McDiarmid's bounded-differences inequality on finite Bernoulli product spaces;
  * the finite form of Schoenberg's embedding;
  * the decomposition of an even graph into closed trails, and Petersen's 2-factor theorem;
  * Reshetnyak's gluing theorem for compact CAT(0) spaces, and strict negative type of Hilbert spaces, real
    trees and real hyperbolic spaces (Lemma 8.37);
  * Lovász's `Θ(C̄₅) = √5`.

## 6. Results

The paper-to-Lean key, in the numbering of version 2 of the paper, is in `FORMALIZATION.md` §1.
It gives, for every theorem, proposition, lemma and corollary, the Lean statement, the theorem
that proves it, the hypotheses of the statement, and the file.  The Lean identifiers of §8 keep
the numbers of version 1: for example, `PartII.Theorem_8_11_i` is Theorem 8.12 (i).  Docstrings
and comments use the numbers of version 2.

The key for versions 7 and 8 and package 2.5, in the numbering of version 8, is in `FORMALIZATION.md` §9.2.  The
Lean identifiers of Sections 7.5–7.7, 8.6, 8.7 and 9.6 carry the numbers of version 7, which version 8 keeps.  Those
of Section 8.8 carry no number (`Lemma_Ks_*`, `Theorem_Ks_*`, `Corollary_Ks_*`, `Proposition_Ks_*`), nor do the
examples after Corollary 8.21 (`Example_*`) and `Theorem_Cubic_L_Bound`.

The key for package 2.6 is in `FORMALIZATION.md` §10.2.  Its identifiers carry the numbers of version 8
(`Theorem_8_31`, `Corollary_8_32`, `Seven.Theorem_8_34_i`, …); Theorem 8.34 is that of the census of version 5.

## 7. Axiom check and exact-type check

The checks of the root, described first, are those of version 2.4 (the files are unchanged); the build of
version 2.5 gives the same results: 120 of 120 standard in AllChecks and 100 of 100 `AUDIT EXACT` in TypeCheck.
The checks of the files added in version 2.5 follow.

Building `CapsetPaper.AllChecks` and running `tools/axioms/axiom_table.py` on the log gives:
* 120 `#print axioms` lines;
* every line reports exactly `propext`, `Classical.choice` and `Quot.sound`;
* no line is missing.

The 120 lines cover:
* Stage 1;
* the 22 metric statements (21 in `Library.lean`, plus `CAT0_iff_comparison`);
* `StrassenDuality`, `AsymptoticRankIsLimit`, `TauSpec` and `MeanWidthThreePoints`;
* every Part I–III statement (`FORMALIZATION.md` §1), with one unconditional theorem per
  statement.  The exception is `AsymptoticRankIsLimit`, which has `asymptoticRankIsLimit` and its
  exact-binder form `asymptoticRankIsLimit_exact`;
* the conditional forms: `theoremA_of`, `theoremB_of`, `theoremA_of_lemma5_2`,
  `theoremB_of_lemma5_2`, `thm4_6_of_cor3_3`, `prop5_5_of_lemma5_4`, `theorem_8_6_i_of_K1K3K2`,
  `theorem_8_14_of_cat0`, `prop_10_4_of_maj` and `fact_alpha_small_of_C7`.
  The internal premises of `theorem_8_6_i_of_K1K3K2`, `theorem_8_14_of_cat0` and
  `prop_10_4_of_maj` are discharged by `theorem_8_6_i`, `theorem_8_14` and
  `polygon_majorization`;
* the six statements added in version 4 of the paper (`PartII/Colour/Statements.lean`), with one
  unconditional theorem each;
* the bridge required by the docstring of `CompHyp/ConeCert.lean`
  (`PartI.Euclid.harm3_bridge`: `ConeCert.Dstar = CapsetPaper.Dstar` for nonnegative arms);
* `PartII.Maj.polygon_majorization`.

**Exact-type check** (`tools/axioms/TypeCheck.lean`; regeneration in `tools/README.md`):
* 100 of the 101 frozen statements are proved by a theorem of exactly their type; the 101st is
  Theorem 8.3 = (H14).  The 100 include the two statements added in version 2,
  `PartII.Proposition_L` and `PartII.Conj_10_3_evidence`, and the six added in version 2.2
  (`PartII/Colour/Statements.lean`).
* All 100 checks report `AUDIT EXACT`, with 0 mismatches.
* "Exactly" means that the theorem's type is alpha-equivalent to `∀ params, S params` after the
  universe parameters are matched.
* The 100 theorems depend only on the standard axioms.

In versions 2–2.4 the only statement without a theorem is `Theorem_8_3`, which is (H14) by design.  Version 2.5
proves it from (H3) at every field (`PartI.QH.partII_theorem_8_3_of_H_field`); since that theorem has a premise,
`Theorem_8_3` still has no theorem of exactly its type.

The generator (`tools/axioms/FindProofs.lean`) scans:
* the statement files of Parts I–III, including `PartII/Colour/Statements.lean`;
* `Metric/Library.lean`, `Spectral/Point.lean`, `Spectral/MeanWidth.lean`, `Tensor/Basic.lean`;
* the frozen statements `CAT0_iff_comparison` (`Metric/CAT0.lean`) and `TauSpec`
  (`Tensor/Graph.lean`).

A grep of all frozen files for argument-free `Prop` definitions, and for docstrings saying
"Statement"/"to be proved", finds no other frozen statement.

### Version 2.5

* **Axioms.**  The 13 check files of version 2.5 (ten in `AxiomsCheck/`, `QHCheck/AxQH.lean`, `ZhouCheck/AxZhou.lean`
  and `ZhouCheck/AxNoZhou.lean`) contain 257 `#print axioms` lines (254 distinct declarations: `StarsAllAxioms.lean`
  repeats the three lines of `StarsAxioms.lean`).  They cover the theorem of each of the 61 added statements (for the 16
  statements on `τ`, both the closed theorem `*_tau` of `CapsetPaper/V25/Tau.lean` and the theorem `*_tau_of`),
  every public theorem of `PartII/Zhou/`, the main theorems of `PartI/QH/` and the theorems of
  `PartI/QH/NoZhou.lean`.  All 257 lines report only
  `propext`, `Classical.choice` and `Quot.sound`, or a subset of these (nine declarations depend on no axiom).
* **Exact-type check** (`tools/axioms/TypeCheckV25.lean`, generated by `tools/axioms/gen_typecheck_v25.py` from the
  output of `P2Check/FindProofsV25.lean`): all 61 added statements are proved by a theorem of
  exactly their type (`AUDIT EXACT`).  The results of `PartI/QH/` and `PartII/Zhou/` are stated directly as theorems
  and are not part of this check.
* **Statement files.**  `tools/check_statements_v25.sh` checks the 33 files of `tools/STATEMENT_HASHES.txt` and the
  10 statement files of version 2.5 listed in `tools/STATEMENT_HASHES_V25.txt`: `statement files unchanged (43)`.
* **Forbidden constructs.**  `tools/check_forbidden_v25.sh` checks every Lean folder of the package for the
  constructs of `tools/check_forbidden.sh` and also `sorryAx`, `unsafe`, `opaque` declarations, `set_option debug`,
  `@[csimp]`, `run_cmd` and `addDecl`: `no forbidden constructs in 3049 files`.
* **The 61 added statements** (`FORMALIZATION.md` §9.2) are in namespace `CapsetPaper.PartII` (53) and
  `CapsetPaper.Shannon` (8): Section 8.6 and its examples (37), Lemmas 8.33 and 8.36 (2), Section 8.8 (13, `Lemma_Ks_*`
  to `Theorem_Ks_J73Full_tau`), `Theorem_Cubic_L_Bound` (1) and Section 9.6 (8).
* **Generator.**  `P2Check/FindProofsV25.lean` is the finder of version 2.4 (`tools/axioms/FindProofs.lean`), run on
  the environment of `CapsetPaper/V25/All.lean`, with the 61 added statements in its list `extraStmts`.

### Version 2.6

* **Axioms.**  The five new files `AxiomsCheck/OddCycleAxioms.lean`, `IntegrationShape.lean`, `SevenAxioms.lean`,
  `SevenIntegrationShape.lean` and `V26ClosedAxioms.lean` contain 41 `#print axioms` lines (38 distinct declarations:
  `theorem_8_31`, `Seven.theorem_8_34_i` and `Seven.theorem_8_34_ii` appear twice).  They cover the theorem of each of
  the 10 added statements, the theorems `*_of` that `CapsetPaper/V26/Closed.lean` closes, the checkers and lifts of
  the certificates, `census_cover`, `census_counts` and `tau_le_add`.
  All 41 report only `propext`, `Classical.choice` and `Quot.sound`, or a subset (one declaration depends on no axiom).
* **Exact-type check** (`tools/axioms/TypeCheckV26.lean`, generated by `tools/axioms/gen_typecheck_v26.py` from the
  output of `P2Check/FindProofsV26.lean`): all 10 added statements are proved by a theorem of exactly
  their type (`AUDIT EXACT`).
* **Earlier checks in the build of version 2.6:**
  AllChecks 120 of 120 standard, TypeCheck 100 of 100 and TypeCheckV25 61 of 61 `AUDIT EXACT`, and all 257 lines of the
  version 2.5 axiom files standard.
* **Statement files.**  `tools/check_statements_v26.sh` checks the 33 files of `tools/STATEMENT_HASHES.txt`, the 10 of
  `tools/STATEMENT_HASHES_V25.txt` and the 5 of `tools/STATEMENT_HASHES_V26.txt`:
  `statement files unchanged (48)`.
* **Forbidden constructs.**  `tools/check_forbidden_v25.sh` covers every Lean folder of version 2.6:
  `no forbidden constructs in 4893 files`.
* **Generated modules.**  The 1,795 modules listed in `GENERATED.sha256` were regenerated from `data/` by
  `gen/run_gen.py` in the build of version 2.6 and matched the list byte for byte.
* **The 10 added statements** (`FORMALIZATION.md` §10.2): `PartII.Theorem_8_31`, `PartII.Corollary_8_32`,
  `PartII.Corollary_8_32_tau`, `PartII.Theorem_H15_Discharge`, `PartII.TheoremC_noH15`, `PartII.Corollary_8_7_noH15`,
  `PartII.Seven.Theorem_8_34_i`, `_ii`, `_iii` and `_iii_partial` (namespace `CapsetPaper`).
* **Generator.**  `P2Check/FindProofsV26.lean` is the finder of version 2.4, run on the environment of
  `CapsetPaper/V26/All.lean`, with the 10 added statements after the marker "statements added in package version 2.6"
  in its list `extraStmts`.

### Version 2.7

* **Axioms.**  `AxiomsCheck/V27Axioms.lean` prints the axioms of 32 theorems (`record/V27Axioms_output.txt`).
  `theorem_8_34_ii_v8`, `theorem_8_34_iii_v8_of`, `part_ii_v8` and the 24 theorems `Box8.G<k>.bound` depend on
  `propext`, `Classical.choice` and `Quot.sound`; `census_cover_v8`, `boxIdxV8_split` and `newBoxIdxV8_sub` on
  `propext` and `Quot.sound`; `census_counts_v8` and `idx_v8_eq` on no axiom.
* **Statement files.**  `tools/check_statements_v27.sh` checks the 50 files of `tools/STATEMENT_HASHES.txt`,
  `tools/STATEMENT_HASHES_V25.txt`, `tools/STATEMENT_HASHES_V26.txt` and `tools/STATEMENT_HASHES_V27.txt`:
  `statement files unchanged (50)`.
* See `FORMALIZATION_V27.md` for the statements, the certificates and the checks of the build record.
