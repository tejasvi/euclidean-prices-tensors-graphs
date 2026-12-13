# Certificates added in version 5 of the paper

This folder holds copies of three ancillary directories of version 5 of *Euclidean prices for tensors and
graphs*. They are data with their own Python checkers; **they are not checked by Lean**. The Lean development
in this package is unchanged from package version 2.2 (see `../README.md` and `../FORMALIZATION.md` §7).

| folder | paper | content |
|---|---|---|
| `disc3/` | Corollary 8.7 (the graphs K3+K2, K3+P3, paw+K2) | 16 box-certificate files, 318 leaves: sum_E d <= L(G) C(d) for every Ptolemaic pseudometric; replaces the hypothesis (H15) of version 4 |
| `census7/` | Theorem 8.34, Lemma 8.33, Remark 8.35 (connected graphs on seven vertices) | the 853-graph census with metric identities, the partition, and 386 box-certificate files (17168 leaves) |
| `thmG/` | Theorem 8.31 and Corollary 8.32 (graphs with an odd cycle) | window certificates for every number of edges, two exact verifiers, working notes and two audits |

Each folder has its own README and a `SHA256SUMS` file.

## How to check
Python 3.9 or later. `thmG/` and `census7/r42_verify.py` need sympy; `census7/box/independent/` needs numpy;
everything else uses only the standard library. Every program exits with a nonzero status if a check fails.

```
cd disc3 && python3 r53_verify.py *_diam.jsonl && python3 disc3_cover.py \
         && (cd independent && python3 check_disc3_independent.py ..)
cd thmG && PYTHON=python3 bash run_thmG.sh 4
cd census7 && python3 r42_verify.py && python3 check_partition.py \
         && bash box/run_census7_box.sh /tmp/census7_work \
         && (cd box/independent && python3 check_census7_box.py ../../r42_certificates.json ../LIST_box.txt \
                /tmp/census7_work /tmp/census7_work/census7_independent.json 4)
```

Expected last lines: `SUMMARY: 16 of 16 files verified`, `ALL PAIR ORBITS COVERED` and
`INDEPENDENT: 16 files OK; coverage COMPLETE` (disc3); `thmG: ALL CHECKS PASSED`; for census7, r42_verify.py
ends with its SUMMARY (exit status 0), check_partition.py with `ALL CHECKS PASSED`, the box run with
`ALL 59 GRAPHS PROVED`, and the second checker with a `TOTALS` line containing `"all_ok": true`.

`r53_verify.py` in `disc3/` and in `census7/box/` is the box verifier of the paper's ancillary directory
`graphs/cbar/` in its version 5 form: it rejects McCormick rows on a repeated coordinate and rows outside the
classes declared in each file. The paper's other certificates, and the driver `run_all.sh` that runs every
checker, are in its ancillary files; the box certificates of Theorems 8.6 and 8.12 are also checked by the
Lean kernel (`CapsetPaper/PartII/Box/Data/`).
