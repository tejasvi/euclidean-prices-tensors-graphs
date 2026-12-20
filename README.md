# Certificates, checkers and Lean proofs: Euclidean prices for tensors and graphs

These are the ancillary files (Lean package version 2.5) accompanying version 8 of the paper

> Tejasvi Singh Tomar, *Euclidean prices for tensors and graphs*, version 8, 2026. https://doi.org/10.5281/zenodo.25463694 (version 8; concept DOI 10.5281/zenodo.24755187)

Parts I and II use named results of OpenAI preprints, stated in Sections 2.3 and 8.1; Part III uses none. The results taken from three OpenAI preprints (2026), "Euclidean geometry in the asymptotic spectrum of tensors", "The matrix multiplication exponent is nine fourths" and "Arithmetic tensor geometry", are stated once, as (H1)–(H12), in Section 2.3 of the paper; Part II and the lower bound of Corollary 7.7 also use (H13), a theorem of the Lean library accompanying the second of them, stated in Section 8.1.

## Version 2.5

Version 2.5 of the Lean 4 / Mathlib formalization (`anc/lean/`, packed as `paper2_lean_v2_5.tar.xz` in Zenodo software record https://doi.org/10.5281/zenodo.25463693, concept DOI 10.5281/zenodo.24755184) keeps every file of version 2.4 byte for byte, except `anc/lean/README.md` and `anc/lean/FORMALIZATION.md`, and adds 81 files (75 Lean files outside `tools/` and 6 tool files) formalizing:
- Sections 7.5–7.7 (`CapsetPaper/PartI/QH/`): quadratic height, nearly balanced formats, and the worst odd-order format;
- Theorem 8.3 as proved in Appendix C (`CapsetPaper/PartII/Zhou/`): Zhou's quadratic mass inequality, over infinite fields with no hypothesis and over every field from (H3);
- Section 8.6 (`PartII/Colour/`, `PartII/Clique/`, `PartII/NegType/`, `PartII/Random/`, `PartII/LineHard/`): random graphs, clique decompositions, prices of negative type, resistance, and gap-preserving reductions for Corollaries 8.29–8.30, plus Lemmas 8.33 and 8.36;
- Section 8.8 (`CapsetPaper/PartII/KsDecomp/`): odd clique decompositions beyond triangles and the Johnson graph J(7,3);
- Section 9.6 (`CapsetPaper/PartIII/Stars/`): star patterns and Zhu's lower bounds for complements of odd cycles;
- `CapsetPaper/V25/Tau.lean` (closed forms of the 16 added statements on tau) and `CapsetPaper/V25/All.lean` (importing the version 2.4 root and every added module).

Every proved statement depends only on `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`, no added axiom and no `native_decide`. Clean build of version 2.5: 3,046/3,046 modules; TypeCheck 100/100 and TypeCheckV25 61/61 `AUDIT EXACT`; AllChecks 120/120 and all 257 added `#print axioms` lines standard; 43 statement files and 3,049 Lean files checked for forbidden constructs. Theorems 8.31 and 8.34 and Corollary 8.32 are not formalized in Lean. See `FORMALIZATION.md` (a copy of `anc/lean/FORMALIZATION.md`) and `anc/lean/README.md` for full details.

**Version 8 graph certificates (`census7/` and `ks_odd/`):** this GitHub repository keeps the pre-v8 directories `anc/exact/`, `anc/graphs/` and `anc/shannon/` from tag `v2.4` alongside the updated Lean 2.5 tree in `anc/lean/`. The full version 8 ancillary archive `anc.tar.xz` (771,896,480 bytes, 4,743 files), including the updated `graphs/census7/` (leaving 3 of the 853 connected seven-vertex graphs open) and the new `graphs/ks_odd/` certificates with independent verifiers, is archived on the Zenodo paper record https://doi.org/10.5281/zenodo.25463694 (concept DOI 10.5281/zenodo.24755187).

## Checking

Run each command from the directory named before it.

```
anc/exact:    bash check_all.sh 8
anc/graphs:   bash run_all.sh
anc/shannon:  python3 -I verify_packings.py
anc/lean:     lake exe cache get; LEAN_NUM_THREADS=8 lake build CapsetPaper CapsetPaper.AllChecks
anc/lean:     LEAN_NUM_THREADS=8 lake build CapsetPaper.V25.All
anc/lean:     lake build CapsetPaper.OAIBridge.H579 && lake env lean P2Check/AxAll.lean
anc/lean:     for f in AxiomsCheck/*.lean QHCheck/AxQH.lean ZhouCheck/*.lean; do lake env lean "$f"; done
anc/lean:     lake env lean tools/axioms/TypeCheckV25.lean 2>&1 | grep 'AUDIT '
anc/lean:     tools/check_statements_v25.sh && tools/check_forbidden_v25.sh
```

Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`anc/lean/lean-toolchain` and `anc/lean/lake-manifest.json`). Keep `LEAN_NUM_THREADS` capped (the largest single module needs up to 17.8–18.4 GiB of memory; see `anc/lean/README.md` §3).

## License

The files are licensed under the Apache License 2.0, whose text is in `LICENSE`.
