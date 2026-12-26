# Certificates, checkers and Lean proofs: Euclidean prices for tensors and graphs

These are the ancillary files (Lean package version 2.7) accompanying version 8 of the paper

> Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, version 8, 2026. https://doi.org/10.5281/zenodo.25463694 (version 8; concept DOI 10.5281/zenodo.24755187)

Parts I and II use named results of OpenAI preprints, stated in Sections 2.3 and 8.1; Part III uses none. The results taken from three OpenAI preprints (2026), "Euclidean geometry in the asymptotic spectrum of tensors", "The matrix multiplication exponent is nine fourths" and "Arithmetic tensor geometry", are stated once, as (H1)–(H12), in Section 2.3 of the paper; Part II and the lower bound of Corollary 7.7 also use (H13), a theorem of the Lean library accompanying the second of them, stated in Section 8.1.

## Version 2.7

Version 2.7 is a software-only release of the Lean 4 / Mathlib formalization (`anc/lean/`, packed as `paper2_lean_v2_7.tar.xz` in Zenodo software record https://doi.org/10.5281/zenodo.25653613, concept DOI 10.5281/zenodo.24755184); the paper remains version 8. It keeps every file of version 2.6 byte for byte, except `README.md` and `anc/lean/README.md`, and adds 22 files in `anc/lean/`:

- `CapsetPaper/PartII/V27/`: `GBox.lean` (the leaf checker), `CensusV8.lean` (generated from the census of version 8) and `Main.lean`, with Theorem 8.34 (ii) for all 83 box graphs of the census of version 8, with no named input, and Theorem 8.34 (iii) for the 850 graphs of the version 8 lists in the form `theorem_8_34_iii_v8_of`, which takes as arguments the same four package theorems as the version 2.6 form;
- `AxiomsCheck/V27Axioms.lean`, `tools/STATEMENT_HASHES_V27.txt`, `tools/check_statements_v27.sh`, the generators `gen/count_box8.py`, `gen/gen_census8.py`, `gen/launch/` and `gen/rev1/`, the regeneration script `gen/regen_v27.py`, `GENERATED_V27.sha256`, `GENERATED_V27_UNITS.tsv`, `FORMALIZATION_V27.md` (the description of version 2.7) and `record/` (the build record: the final unit, the axioms output and three reports).

Not included: V27/Closed.lean (the closed form of theorem_8_34_iii_v8_of, left for a later package version); the 11,427 generated certificate modules under CapsetPaper/PartII/V27/Box8 are not in git and are rebuilt by gen/regen_v27.py (step 1) or taken from the archive file on Zenodo.

`gen/regen_v27.py` regenerates the generated modules from the version 8 ancillary data (`graphs/census7/` in `anc.tar.xz` on the Zenodo paper record) and checks them against `GENERATED_V27.sha256`; the Zenodo software record also holds the regenerated certificate modules as `lean27_generated_modules_20261226.tar.zst`, to be extracted in `anc/lean/`. The axioms printed by `AxiomsCheck/V27Axioms.lean` for its 32 theorems are `propext`, `Classical.choice` and `Quot.sound`, or a subset. See `anc/lean/FORMALIZATION_V27.md` and `anc/lean/README.md`.

## Version 2.6

Version 2.6 is a software-only release of the Lean 4 / Mathlib formalization (`anc/lean/`, packed as `paper2_lean_v2_6.tar.xz` in Zenodo software record https://doi.org/10.5281/zenodo.25477376, concept DOI 10.5281/zenodo.24755184); the paper remains version 8. It keeps every file of version 2.5 byte for byte, except `README.md`, `anc/lean/README.md` and `anc/lean/FORMALIZATION.md`, and adds 2,245 files in `anc/lean/`:
- `CapsetPaper/PartII/OddCycle/` (29 modules): Theorem 8.31 (the odd-cycle bound, including its computer-assisted part: 105 transcribed leaf certificates, one hand-written leaf and 88 region certificates, all checked by the kernel), Corollary 8.32 with its statement on tau, and a derivation of (H15) from (H1), (H5), (H6), (H13) and (H14);
- `CapsetPaper/PartII/Seven/` (11 hand-written modules and 1,795 generated modules, which ship): Theorem 8.34 for the census of version 5 of the paper (part (i) for 752 graphs, part (ii) for 59 graphs with box certificates, part (iii) for 826 graphs; the 24 box graphs added in paper versions 7 and 8 are not formalized) and subadditivity of tau over edge partitions (`tau_le_add`);
- `CapsetPaper/V26/Closed.lean` (closed forms of the added statements, including Theorem C and Corollary 8.7 without (H15)) and `CapsetPaper/V26/All.lean` (importing `CapsetPaper.V25.All` and every module added in 2.6);
- five check files in `AxiomsCheck/`, `P2Check/FindProofsV26.lean`, `tools/STATEMENT_HASHES_V26.txt`, `tools/check_statements_v26.sh`, `tools/axioms/gen_typecheck_v26.py`, `tools/axioms/find_proofs_v26.out`, `tools/axioms/TypeCheckV26.lean`, `data/` (392 files from the version 5 census), `gen/` (generators of the 1,795 modules) and `GENERATED.sha256`.

Every proved statement depends only on `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`, no added axiom and no `native_decide`. Clean build of version 2.6 from source with `lean` in dependency order: 4,890/4,890 modules; TypeCheck 100/100, TypeCheckV25 61/61 and TypeCheckV26 10/10 `AUDIT EXACT`; AllChecks 120/120 and all 298 `#print axioms` lines of the check files standard; 48 statement files unchanged; 0 forbidden constructs in 4,893 Lean files; all 1,795 generated modules reproduced byte for byte from `data/` via `python3 -B gen/run_gen.py`. See `FORMALIZATION.md` (Section 10, a copy of `anc/lean/FORMALIZATION.md`) and `anc/lean/README.md` for full details.

**Version 8 graph certificates (`census7/` and `ks_odd/`):** this GitHub repository keeps the pre-v8 directories `anc/exact/`, `anc/graphs/` and `anc/shannon/` from tag `v2.4` alongside the updated Lean 2.6 tree in `anc/lean/`. The full version 8 ancillary archive `anc.tar.xz` (771,896,480 bytes, 4,743 files), including the updated `graphs/census7/` (leaving 3 of the 853 connected seven-vertex graphs open) and the new `graphs/ks_odd/` certificates with independent verifiers, is archived on the Zenodo paper record https://doi.org/10.5281/zenodo.25463694 (concept DOI 10.5281/zenodo.24755187).

## Checking

Run each command from the directory named before it.

```
anc/exact:    bash check_all.sh 8
anc/graphs:   bash run_all.sh
anc/shannon:  python3 -I verify_packings.py
anc/lean:     lake exe cache get; LEAN_NUM_THREADS=8 lake build CapsetPaper CapsetPaper.AllChecks
anc/lean:     LEAN_NUM_THREADS=8 lake build CapsetPaper.V26.All
anc/lean:     python3 gen/regen_v27.py --data <path>/graphs/census7 --jobs 3   # version 2.7, step 1 (on a tree without CapsetPaper/PartII/V27/Box8)
anc/lean:     LEAN_NUM_THREADS=8 lake build CapsetPaper.PartII.V27.Main     # version 2.7, step 2
anc/lean:     lake env lean AxiomsCheck/V27Axioms.lean                      # version 2.7, step 3
anc/lean:     lake build CapsetPaper.OAIBridge.H579 && lake env lean P2Check/AxAll.lean
anc/lean:     for f in AxiomsCheck/*.lean QHCheck/AxQH.lean ZhouCheck/*.lean; do [ "$f" = AxiomsCheck/V27Axioms.lean ] || lake env lean "$f"; done
anc/lean:     lake env lean tools/axioms/TypeCheckV26.lean 2>&1 | grep 'AUDIT '
anc/lean:     tools/check_statements_v27.sh && tools/check_forbidden_v25.sh
```

Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`anc/lean/lean-toolchain` and `anc/lean/lake-manifest.json`). Keep `LEAN_NUM_THREADS` capped (the largest single module needs up to 17.8–18.4 GiB of memory; see `anc/lean/README.md` §3, which also gives the `python3 -B gen/run_gen.py` regeneration check for the 1,795 generated modules and the steps of version 2.7).

## License

The files are licensed under the Apache License 2.0, whose text is in `LICENSE`.
