# Lean formalization of *Euclidean prices for tensors and graphs*

Version 2.4, 2026-12-18.  This document describes the Lean 4 development that accompanies the paper.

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
of version 6 of the paper (its Sections 7.5–7.7) are not formalized. Details are in `FORMALIZATION.md` §8.

**Version 2.3** follows version 5 of the paper.  It changes only this file and `FORMALIZATION.md`, and adds the
folder `certificates/` with the certificates of version 5 as data with their Python checkers (not checked by Lean;
see `certificates/README.md`).  All Lean files, including `tools/STATEMENT_HASHES.txt`, are as in version 2.2.
Version 5 of the paper keeps every number of version 4.  It proves Theorem 8.3 (the named hypothesis H14) on paper
and replaces H15 by certificates; in Lean both remain named hypotheses.  Its new results (Lemma 8.26 to Remark 8.35,
and Appendix C) are not formalized (`FORMALIZATION.md` §7).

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
  say "to be proved"; §7 shows that all statements are proved.
* **External results** enter only as explicit premises of the statements:
  * the fifteen results (H1)–(H15) of three preprints and of three further sources (§2.3, §8.1),
    stated in `CapsetPaper/Hyp/`;
  * three computational hypotheses (`ConeCert`, `Search4D`, `B45Unsat`), stated in
    `CapsetPaper/CompHyp/`.
  A statement assumes exactly the hypotheses of its "Assume …" clause (`FORMALIZATION.md` §1).
* **Classical results are proved, not assumed.** This covers Strassen's duality theorem, the metric
  geometry used from [BH] and other sources, Fekete's limit for the asymptotic rank, the mean width
  of three planar points, and the vertex form of Reshetnyak's majorization theorem (§5.4).
* **Proofs.** Every statement has a theorem, with one exception by design: Theorem 8.3, which *is*
  hypothesis (H14).
* **Inventory.** `FORMALIZATION.md` has the detailed inventory:
  * the paper-to-Lean key, in the numbering of version 2 of the paper;
  * the named hypotheses with their sources and exact Lean forms;
  * every difference in form between a Lean statement and the paper's;
  * what is not formalized.
* **Axioms.** No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` or
  `extern` (`tools/check_forbidden.sh`).  Every theorem listed in `CapsetPaper/AllChecks.lean` depends
  only on `propext`, `Classical.choice` and `Quot.sound`.  Large finite verifications use
  `decide +kernel`, which is checked by the kernel.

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

**Measured clean build** (2026-12-04):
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
41k lines, plus the nine files of `PartII/Colour/`); `CapsetPaper/` has 2,958 Lean files in all.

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
| `Staircase.lean`, `TreeCriterion.lean`, `HarmonicMean.lean` | Stage 1: Lemma 6.1's staircase, the §7.3 criterion, the derivative range of Lemma 5.2 |
| `Statements.lean` | index of all statements and hypotheses |
| `AllChecks.lean` | axiom check (not imported by the root; generated by `tools/axioms/gen_allchecks.py`) |

The project root contains `CapsetPaper/`, `CapsetPaper.lean`, `lakefile.toml`,
`lake-manifest.json`, `lean-toolchain`, `README.md`, `FORMALIZATION.md` and `tools/` (§3,
`tools/README.md`).

Further check files contain more `#print axioms` lines, including auxiliary lemmas:
* `Metric/Proof/Check.lean`: 23 lines, the 22 metric statements and `MeanWidthThreePoints`;
* `PartI/Proof/Check.lean`: 23 lines, the Part I statements proved in `PartI/Proof/`,
  `theoremA`/`theoremB`, the §6.1 assembly and the reusable tools;
* `PartI/Euclid/Check.lean`, `PartII/Check.lean`, `PartIII/Check.lean`,
  `Tensor/Strassen/Check.lean`.

## 5. Trust base

Beyond Lean's kernel and Mathlib, a proof in this development relies on the hypotheses in the
premises of its statement, and nothing else.

### 5.1 Named hypotheses (H1)–(H15)

The fifteen external results are `Prop`s in `Hyp/PartI.lean` (H1–H12, stated in §2.3 of the
paper) and `Hyp/PartII.lean` (H13–H15, §8.1 of versions 2–4).  Version 5 of the paper proves (H14), as Theorem 8.3,
and no longer uses (H15); in Lean both remain named hypotheses (see above and `FORMALIZATION.md` §7).
For (H5), (H6), (H7) and (H9), version 2.4 also derives these `Prop`s from restated theorems of OpenAI's Lean library
(`CapsetPaper/OAIBridge/`, `FORMALIZATION.md` §8).
`FORMALIZATION.md` §2 lists each with its source and exact Lean form, and §3 lists every difference in form.  Where the paper uses (H1), (H3) or
(H10) over the algebraic closure (Lemma 5.2, Theorems A and B), the statements take
`H_calc (AlgebraicClosure k)`, `H_field k (AlgebraicClosure k)` and
`H_tripod (AlgebraicClosure k)`.  (H12) is stated, but no formalized statement uses it.

### 5.2 Computational hypotheses

Each is a precise mathematical statement of what an ancillary program verifies.  For `Search4D` and
`B45Unsat` it is exactly the program's output.  For `ConeCert`, the pointwise statement over the
exact reals follows from the checker's box verification modulo the trusted items listed below.
The programs and certificates are in the paper's ancillary directory `anc/`; they are not
reproduced in Lean.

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
    identical (re-run 2026-12-02 from `tools/`).  This identity is established outside the kernel
    (compiled `#eval` plus SHA-256), like the hashes that tie the files to the `cake_lpr` runs.

### 5.3 Not formalized

See `FORMALIZATION.md` §4: remarks other than Remark 9.8, Observation 10.1, the conjectures
(for Conjecture 10.3 only the evidence is formalized), the questions, run statistics, and the
internals of the three computations.  Theorem 8.3 is (H14) and is assumed (version 5 proves it on paper, in
Appendix C).  The additions of versions 3–5 are listed in `FORMALIZATION.md` §5–§7.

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

## 6. Results

The paper-to-Lean key, in the numbering of version 2 of the paper, is in `FORMALIZATION.md` §1.
It gives, for every theorem, proposition, lemma and corollary, the Lean statement, the theorem
that proves it, the hypotheses of the statement, and the file.  The Lean identifiers of §8 keep
the numbers of version 1: for example, `PartII.Theorem_8_11_i` is Theorem 8.12 (i).  Docstrings
and comments use the numbers of version 2.

## 7. Axiom check and exact-type check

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

The only statement without a theorem is `Theorem_8_3`, which is (H14) by design.

The generator (`tools/axioms/FindProofs.lean`) scans:
* the statement files of Parts I–III, including `PartII/Colour/Statements.lean`;
* `Metric/Library.lean`, `Spectral/Point.lean`, `Spectral/MeanWidth.lean`, `Tensor/Basic.lean`;
* the frozen statements `CAT0_iff_comparison` (`Metric/CAT0.lean`) and `TauSpec`
  (`Tensor/Graph.lean`).

A grep of all frozen files for argument-free `Prop` definitions, and for docstrings saying
"Statement"/"to be proved", finds no other frozen statement.
