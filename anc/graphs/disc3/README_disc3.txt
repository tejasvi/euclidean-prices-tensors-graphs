graphs/disc3/  --  box certificates: kappa_P(G) = L(G) for the three disconnected graphs of Corollary 8.7
                    (K3+K2, K3+P3, paw+K2), using only the triangle and Ptolemy inequalities.

Statement certified. For G in {K3+K2 (L = 25/8), K3+P3 (L = 49/12), paw+K2 (L = 49/12)} and every Ptolemaic
pseudometric d on V(G):
    sum_{e in E(G)} d(e) <= L(G) * C(d),   C(d) = 2 max_lambda sum_{u,v} lambda_u lambda_v d(u,v) = 2 max lambda^T D lambda,
the sum running over ORDERED pairs (u,v) and lambda over probability vectors on V(G).

Vertex labels (graph names as in the files):
  K3uK2  : n = 5, edges 01 02 12 34
  K3uP3  : n = 6, edges 01 02 12 34 45
  pawuK2 : n = 6, edges 01 02 12 03 45          (paw = triangle 012 with the pendant edge 03)

Reduction to the cases.
- d = 0: both sides are 0.
- d != 0: let (u,v) be a diameter pair, d(u,v) = max d > 0. Both sides scale linearly and Ptolemy's inequality is
  scale-invariant, so assume d(u,v) = 1. Let e* be the chosen representative of the orbit of (u,v) under the
  automorphism group of G, and sigma an automorphism with sigma(u,v) = e*. Then d''(x,y) = d(sigma^-1 x, sigma^-1 y)
  is a Ptolemaic pseudometric with diameter pair e*, d''(e*) = 1, sum_E d'' = sum_E d (sigma preserves E) and
  C(d'') = C(d) (permute lambda). So it suffices to certify, for each orbit, the case "e* is a diameter pair, d(e*) = 1"
  (cap = diam: every distance in [0,1]). disc3_cover.py checks that every pair orbit (edges and non-edges) has such a file.

What a file certifies. The case box of the coordinates (the distances from the two frame points, the ends of e*, to
the other points) is tiled by leaves. For each leaf, the distances of all pairs get validated intervals (the verifier
recomputes them by triangle propagation from the leaf box), and an exact rational dual certificate shows
sum_E d - L z <= 0 for every point satisfying these rows:
  T   triangle inequalities;
  P   Ptolemy's inequality d_ab d_cd <= d_ac d_bd + d_ad d_bc for a quadruple, each product a variable;
  MC  the four McCormick inequalities linking a product variable p = d_k d_l to d_k, d_l (valid from the intervals);
  EPI z >= 2 lambda^T D lambda for explicit rational probability vectors lambda (lower bounds on C(d), z standing for C(d));
  PD  Ptolemy in difference form (permitted, not used in these files).
These rows hold for every Ptolemaic pseudometric in the case, and the objective's coefficient of z is -L < 0, so the
certificate gives sum_E d <= L * max_lambda 2 lambda^T D lambda <= L * C(d). No CAT(0)-only rows (BN, CN, CNG) occur;
the verifier rejects any row not permitted by the file's declared use = T,P,PD (besides the auxiliary MC/EPI rows).
  K3uK2 : 3 files, 72 leaves;  K3uP3 : 5 files, 114 leaves;  pawuK2 : 8 files, 132 leaves.  All leaves of kind 'lp'.

Verification (standard library only, exact rational arithmetic; the verifier exits nonzero on any failure):
  python3 r53_verify.py *_diam.jsonl      -> per file: root box, guillotine tiling, volume identity, every leaf's
                                             certificate rebuilt and checked exactly; "SUMMARY: 16 of 16 files verified"
  python3 disc3_cover.py                  -> "ALL PAIR ORBITS COVERED"
r53_verify.py is the published box verifier (graphs/cbar/r53_verify.py) with three changes for version 5: the three
graph definitions; McCormick rows on a repeated coordinate are rejected; rows outside the declared use are rejected
(r53_verify_v5.diff). Logs: verify_disc3_output.txt, cover_disc3_output.txt. Hashes: SHA256SUMS.
