thmG/   Graphs with an odd cycle (Theorem 8.31 and Corollary 8.32): sum_E d <= L_N C(d) with
        L_N = N - 1 + 1/(4(N - 2)), N = |E|, for every graph with an odd cycle and every pseudometric d that satisfies
        Ptolemy's inequality on the quadruples containing one longest edge e* (for K3+K2 with isolated vertices:
        every Ptolemaic d, by the box certificates of Corollary 8.7).

  Structure of the proof (written out in full in notes/). Normalize d(e*) = 1, so
  every edge has length <= 1; a vertex far from e* gives the bound at once. Otherwise take an odd cycle C: a shortest
  odd cycle through e* (Case I), or else a shortest odd cycle of G, which meets e* in at most one vertex (Case IIa:
  one vertex; Case IIi: none). Probability vectors with masses (N-2-M)/(2N-3) on the ends of e* and fixed masses on
  a window of at most six vertices of C reduce the inequality to a local functional F that depends on G only through
  kappa = 1/(N-2) and the window edges; every edge outside the window contributes a term 1 - d(e) >= 0. The signs of
  d(x,a) - d(x,b) along C select a window pattern; each pattern has a certificate at both ends of a kappa-interval,
  and F is affine in kappa.

  Certificates (JSON, exact rationals):
    r39_certs.json               14 window certificates, Case I, cycles of length >= 9, kappa in [0, 1/7]
    r43_caseII_certs_k1_8.json   6 left-end windows, Case IIa, cycles of length >= 9, kappa in [0, 1/8]
    r43_inner_certs_k1_7.json    window D5, Case IIi, kappa in [0, 1/7]  (k1_8: the same on [0, 1/8])
    r43_inner_certs_k1_6.json    D5 and the interior windows A, C, A2, C2 on [0, 1/6] (for C7 + K2)
    r43_small_{I,IIa}_m{1,2,3}_certs.json, r43_small_IIi_m{1,2}_certs.json   whole-cycle certificates for cycles of
                                 length 3, 5, 7 (all N > |C|; Case IIi with |C| = 7 uses the windows above)
    r43_small_IIi_m2_disc_certs.json            C5 + K2
    r39_small_m{2,3}_certs.json  the cycles C5 and C7 themselves (23 leaves)
  r43_verify.py checks 90 leaf certificates (PART A: the identity F = P + sum mu*slack + sum c*d at both ends, with
  every slack written in distances, P multilinear and >= 0 at all box vertices, F rebuilt and affine in kappa; leaves
  tile the regions), the coverage of all sign vectors for the case split (PART B), the full functional on explicit
  graphs, 1250 placements (PART C), and 35 deliberate leaf mutations plus one swapped placement, all rejected (PART M).
  r39_verify.py checks the 14 window certificates, end-to-end identities for cycles C_{2m+1}, the coverage of all sign
  vectors, and the 23 certificates for C5 and C7.
  Both use sympy and Python fractions; they share no code with the programs that found the certificates.
  run_thmG.sh [WORKERS] runs both (about 2 minutes with 4 workers) and stops unless each prints ALL CHECKS PASSED.
  Recorded outputs: r39_verify_output.txt, r43_verify_output.txt, run_thmG_output.txt.

  notes/   the authors' working notes with the complete proof: R39_odd_cycles.md (odd cycles: window functional,
           localization, certificates, coverage) and R43_unicyclic.md (the extension to every graph with an odd cycle:
           Lemma 2.1 (localization), the case split of Section 3, Theorem G in Section 5). They use internal labels.
           The title and the "Goal 2" row of R43_unicyclic.md were corrected after the audit (its items P1, P2).
  audit/   two independent adversarial audits of this proof, both with verdict NO ERROR FOUND:
    AUDIT_R39.md   the odd-cycle window certificates (r39_*);
    AUDIT_R43.md   the extension to all graphs with an odd cycle (r43_*), with its own exact verifier and end-to-end
                   checks. Both reports refer to internal notes and file names of the authors' working directory.
