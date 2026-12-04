Ancillary files for the section "Odd-cycle complements in the Shannon spectrum"
============================================================================

Labelling used everywhere: q = 2n+1, vertices of the complement of C_q are Z_q, and two distinct vertices are
NON-adjacent exactly when they differ by +-n (mod q).  A set of vectors in Z_q^d is independent in the d-th strong power
iff every two of them differ by +-n in some coordinate.  (Multiply by n^{-1} for the usual labelling of C_q.)

1. Packings and verifier (Theorem 9.1, the 35-set, and the lower bounds of Theorem 9.2, fourth powers)
   packings/c7bar_d5_35.txt     35 vectors in Z_7^5   (= R + <(3,2,2,1,1)>, Table in the paper)
   packings/c7bar_d4_17.txt     17 vectors in Z_7^4   (an alternative to the Bohman--Holzman set)
   packings/c9bar_d4_16_*.txt   three 16-vectors sets in Z_9^4 (test inputs for the end-to-end checks)
   verify_packings.py           standalone, no dependencies:  python3 -I verify_packings.py
                                two independent checks per set, plus the algebraic description of the 35-set.

2. alpha of the cube of coC7 is 8
   src/pack3d8.c        exhaustive clique search: gcc -O2 -o pack3d8 pack3d8.c && ./pack3d8 9   -> 0 sets of size 9 through 0
   src/bench3d_prof.py  second version (SAT, needs python-sat): the unique profile case is UNSAT.

3. Profiles and the counting proof for n >= 5 (Proposition 9.7)
   src/profiles.py      python3 -I src/profiles.py   (profile/class counts quoted in the paper; values 33-2n+(8-n)^2)

4. Four dimensions, coC7 (no 18-set) and coC9 (no 17-set)
   First level (canonical (x1,x2) count matrices):
     src/cntcanonE.c   q = 7:  ./cntcanonE a0..a6 b0..b6 76    for the 10 class pairs   -> 1,456,271 matrices
                       (md5 of the concatenation in the class-pair order AA,AB,AC,AD,BB,BC,BD,CC,CD,DD:
                        8024c42bd0b5e2cbd58a56659e09482e; see logs/c7bar_4d/manifest.txt)
     src/cntcanonq.c   any q:  ./cntcanonq 9 68 a.. b..       for the 630 class pairs  -> 12,744,052 matrices
                       (md5 of m_00_00 ... m_34_34 concatenated: aa93fbe9192101d96b252acdac50ecbc;
                        per-pair counts in logs/c9bar_4d/summary.txt and gen2_done.txt)
   Second level (exact (x3,x4) search; prints FOUND with a pairwise check, or nothing):
     src/sub18f.c      q = 7:  ./sub18f start stride < matrices          (4 workers: start = 0..3, stride 4)
     src/subq.c        any q:  ./subq 9 start stride 1 5 8 < matrices     (LB=1, CAP=5, WCAP=8 for 17 points)
   Results:
     logs/c7bar_4d/run_w*.txt     END lines: done 364068+364068+364068+364067 = 1,456,271, sat 0
     logs/c9bar_4d/chunk_audit.txt 646 chunks, done 12,744,052, sat 0 (chunk sizes match), run.log for the phases
   Independent checks:
     src/verify_mats.py, src/verify_matsq.py  Python re-enumeration (q = 7: all 10 pairs, logs/c7bar_4d/verify_mats.log)
     src/verify_rows.c   independent C re-enumeration (rows from compositions): all 630 pairs for q = 9 identical
                         (logs/c9bar_4d/verify_rows.log); also all 10 q = 7 lists (logs/c7bar_4d/verify_rows_q7.log)
     src/prof_mvq.py     SAT encoding of the second level (python-sat/CaDiCaL; env Q, LB, CAP, WCAP, NOSYM=1 disables
                         symmetry breaking); logs/c7bar_4d/xcheck_nosym_*.txt, logs/c9bar_4d/xq9_*.out
     src/e2e17.py, src/e2e16q9.py  end-to-end runs of the whole reduction on known 17-sets (q = 7) and 16-sets (q = 9)
   Drivers as used: src/run_c9b.sh, src/gen_missing.py, src/bucket2.py (q = 9).
     src/gen_c9_mats.py  first q = 9 generation round: cntcanonq 9 68 for the pairs in order, stopped after the first 169
                         pairs (log logs/c9bar_4d/summary.txt); src/run_c9b.sh phase 1 generated the other 461
                         (gen2_done.txt).
   data/c9_classes.json the 35 classes of the 495 q = 9 profiles (sum 17, window sums <= 8), in the order used by the q = 9
                        runs: entry i = [lexicographically least profile of class i, F = sum_j a_j a_{j+4}], sorted by F
                        descending.  Pair (i, j), i <= j, has row sums entry i and column sums entry j.  Read by
                        src/gen_missing.py and src/bucket2.py (as out18m/c9_classes.json); the Lean hypothesis Search4D_q9
                        uses the same list.
   Re-check (2026-12-03): cntcanonE.c and cntcanonq.c, rebuilt from these sources, reproduce all 10 q = 7 and all 630
   q = 9 matrix lists byte for byte (the 188 empty q = 9 pairs are empty), and the lines of the 646 q = 9 solver chunks
   are exactly these matrices.

5. Five dimensions: Zhu's box B(4,4,4,4,4) is not good (Theorem 9.3)
   src/goodbox_mu2.py   SAT encoding of conditions (i),(ii) with the lex-minimal class normalisation:
                        python goodbox_mu2.py 4 5 "s1 s2 s3 s4 s5" [timeout]   (env FIX="class:coord:value;..." for subcases)
                        Validation: B(3^3) and B(4^4) not good, B(3^4) good (logs/b45/streamB.log).
   src/boxdfs.c         second solver (bitset DFS), agrees on all small boxes.
   src/b45_driver.py    scheduler used for the last subcases (2 CPU-hour cap per subcase, 4-way splitting).
   logs/b45/sweep.log, streamB2.log   31 of the 35 cases NOT GOOD
   logs/b45/subcubes.txt              the 37 subcases of the 4 remaining cases
   logs/b45/decide_b45.log            11 subcases NOT GOOD, 26 left for the driver
   logs/b45/b45_results.log, b45_FINAL.txt   all 26 NOT GOOD (one split once into 4 parts): B(4^5) is not good.
   Certification (the proof in the paper rests on this): certificates/
     b45_cnfs.tar.xz         the 71 formulas (31 cases + 40 subcases), generated by goodbox_mu2.py with DUMP=<file>
     lrat_certificates.txt   per formula: full CNF SHA-256, LRAT proof size and hash, solve/check time, verdict;
                             all 71 "s VERIFIED UNSAT" by cake_lpr.
     Tools: CaDiCaL 3.1.0 (github.com/arminbiere/cadical, commit e4d9bd9), cake_lpr (github.com/tanyongkiam/cake_lpr,
     commit 033aad5; sources checked against its cake_lpr.sha256).  Scripts: src/lrat_task.sh, src/drat_one.sh,
     src/verify_driver.py; logs in logs/verification_20261202/.
     The 32 pilot formulas (the 31 cases and subcase 429032237535) were certified by src/drat_one.sh in a pilot
     (logs/verification_20261202/pilot_results.txt).  Its one SOLVE-rc=124 line is a pilot timeout of a subcase that the
     driver later certified (results.txt), and its WHOLE-DONE line only marks the end of the 31 cases: 32 + 39 = 71.
     In logs/verification_20261202/FINAL.txt the coC7 count (800000) is a summarizer artifact of the driver; the 40 KEY R
     lines of results.txt are authoritative (done 1456271, sat 0; summed in r7_rerun_summary.txt).

6. Run statistics (CPU-hours and CPU seconds; shared machine, nice 19, at most 4 processes)
   alpha of the cube of coC7 is 8:      under 1 CPU second (either search).
   coC7, four dimensions:  1,456,271 canonical matrices.  Completion search (sub18f.c): 102,989,673,246 nodes,
                           about 9.5 CPU-hours.  Full re-run with the second implementation (subq.c, general q,
                           128-bit domains): all 1,456,271 matrices, no completion, the same node total, about
                           11.4 CPU-hours (logs/verification_20261202/results.txt, lines "KEY R:").
                           SAT cross-check (prof_mvq.py, CaDiCaL 1.9.5): 3,450 random matrices, 1,300 of them without
                           symmetry breaking; all agree (no completion).
   coC9, four dimensions:  12,744,052 canonical matrices (646 chunks, logs/c9bar_4d/chunk_audit.txt).  Completion search
                           (subq.c): 601,446,716,827 nodes (sum of the per-chunk counts in logs/c9bar_4d/chunk_audit.txt); about 100 CPU-hours including the enumeration (about 22
                           CPU-hours enumeration, about 77 CPU-hours search).  SAT cross-check: 1,700 random matrices,
                           600 of them without symmetry breaking; all agree.
   B(4^5):                 first solve (CaDiCaL 1.9.5 via PySAT): about 30 CPU-hours (29 of the 31 cases in under
                           7 CPU seconds each, the others 45 and 451 CPU seconds; 11 subcases in 345-891 CPU seconds;
                           26 subcases up to 1.9 CPU-hours; one subcase split once).  LRAT certification (CaDiCaL 3.1.0 +
                           cake_lpr): solving 20.6 CPU-hours (longest formula 1.5 CPU-hours), checking 2.1 CPU-hours;
                           139 GB of proofs in total (largest 7.9 GB), each checked and then deleted.
   Verification runs of 2026-12-02 in total: 34.4 CPU-hours (LRAT 22.4, coC7 re-run 11.4, SAT samples 0.5).

Software: Python 3.12, python-sat 1.9 (CaDiCaL 1.9.5 backend), gcc 15 with -O2/-O3.  The drivers expect compiled
binaries in ./c/ and output directories out18m/, out_c9_5d/ relative to the working directory.
