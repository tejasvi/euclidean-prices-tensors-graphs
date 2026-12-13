Ancillary data for the section "Graph tensors": certificates and verifiers
==========================================================================

All checks are exact (rational arithmetic). Nothing here uses floating point
to accept a certificate.

Requirements
  Python 3.9 or later. r53_verify.py, r53_assemble.py and the conjK/ scripts other
  than r51_verify_integer.py use only the standard library. census6/ and
  conjK/r51_verify_integer.py need sympy. cbar/independent/check_independent.py
  needs numpy and runs up to 8 worker processes (multiprocessing.Pool(8)).
  petersen/a2_L_bruteforce.py and petersen/a5_bridged_cubic_L.py need numpy; the
  other petersen/ scripts use only the standard library. census7/r42_verify.py and the
  thmG/ verifiers need sympy; census7/box/independent/check_census7_box.py needs numpy.
  The colour/ and disc3/ scripts use only the standard library.
  Every verifier exits with status 1 if any check fails, and run_all.sh stops at
  the first failure. The exceptions are petersen/a1, a2 and a4, which print their
  checks; run_all.sh tests their printed results and stops if one is missing.

Terminology
  The scripts print "Conjecture K for G PROVED". Here "Conjecture K for G" means
  the inequality  sum_{e in E(G)} d(e) <= L(G) C(d)  for every configuration of
  V(G) in a CAT(0) space, where C(d) = 2 max_lambda sum_{u,v} lambda_u lambda_v d(u,v).
  For the graphs of box6/ and disc3/ and for C7bar, C9bar, C11bar, C13bar, C15bar the
  certificates prove it for all Ptolemaic pseudometrics.
  The certificate files are xz-compressed. run_all.sh decompresses them into a
  scratch directory, checks their SHA-256 sums against SHA256SUMS_uncompressed.txt,
  and runs every verifier.

Usage
  bash run_all.sh            (full run)
  bash run_all.sh quick      (skips the independent re-check of the largest file)

Layout
------
census6/   Metric certificates for the connected graphs on 4-6 vertices.
  r13_certificates.json   139 records, one per connected graph on 4, 5 and 6 vertices:
      edge list, L(G) and maxcut, status (certified / bipartite / gap), and for
      "certified" graphs an exact identity
        L*delta(V) - sum_E d = sum_cuts beta*(delta(V) - 4 sum_{j<k} lam_j lam_k d_jk)
                               + sum_tris mu*(d_xz + d_zy - d_xy) + sum rho_jk d_jk,
      with beta, mu, rho >= 0 and each lam a probability vector.
      With the n-point bound delta(V) >= 4 sum lam_j lam_k d_jk, this proves
      sum_E d <= L(G) delta(V) for every semimetric.
      The 10 records with status "gap" are the graphs treated in box6/.
  verify_census6.py   checks:
      - the census (6 + 21 + 112 pairwise non-isomorphic connected graphs);
      - L(G), by enumeration of all 3-colourings;
      - maxcut;
      - every identity, as a sympy polynomial identity;
      - an independent exact LP whose optimum must equal L.
    About 15 s.

box6/      Box certificates for the remaining connected graphs on <= 6 vertices:
           C5, G5 (triangle with a pendant path of length 2), and the 6-vertex graphs
           C5+pendant, net, triangle+pendant P3, G5+pendant, K1v(K4-e)+pendant,
           bowtie+pendant, K5+pendant and K1v(K3+K2).
           (The files for K1v(K3+K2) are in cbar/certs/, prefix K1K3K2_.)
  certs/<name>_F<frame>_e<edge>_edge.jsonl.xz, same format and verifiers as cbar/
  (r53_verify.py via r53_assemble.py, and independent/check_independent.py):
      name        graph (vertex labels as in census6/r13_certificates.json)   L      leaves
      C5          5-cycle (record 5.14)                                       49/12    13
      G5          triangle {1,2,3} with path 1-0-4 (5.10)                      49/12    39
      net         triangle with three pendant edges (6.21)                    5        24
      C5pend      5-cycle with a pendant edge (6.26)                          81/16    66
      triP3       triangle with a pendant path of length 3 (6.31)             81/16    64
      G5pend      G5 with a pendant edge at vertex 0 (6.15)                   81/16    52
      bowtiepend  bowtie with a pendant edge (6.32)                           16/3    101
      K1K4epend   K1v(K4-e) with a pendant edge (6.57)                        36/5     52
      K5pend      K5 with a pendant edge (6.81)                               36/5    505
  Only triangle and Ptolemy rows (with McCormick bounds) are used; the Ptolemy
  difference form occurs in 1 leaf (bowtiepend) and 20 leaves (K5pend). So for
  these nine graphs the Ptolemy relaxation already equals L.
  run_box6.sh runs both verifiers; recorded output in run_box6_output.txt.

petersen/  Exact checks for the line graph of the Petersen graph (Proposition on Lambda(P) in the
           subsection "Random graphs and clique decompositions") and for two claims of the open
           problems section.  Exact arithmetic; a2 and a5 enumerate with numpy integers and evaluate
           omega exactly with Fraction.
  a1_structure_exact.py   structure of Lambda(P): 15 vertices, 30 edges, 4-regular, the 10 stars as
                          its triangles, the distance classes; the 120 triangle equalities of the proof
                          have rank 60 and the unique solution 3/8; the 15 bowtie pairs; Ptolemy at the
                          forced values fails (9/16 > 9/32); Lambda(P) is not properly 3-colourable.
  a2_L_bruteforce.py      L(Lambda(P)) = 64/3 by enumeration of all 3^15 maps V -> {1,2,3}, attained
                          only at the permutations of the weights (12,8,8); next value 169/8;
                          maxcut(Lambda(P)) = 20.  About 10 s.
  a4_spn_certificate.py   J - 2D' = (3/4)P for the metric d' of the proof (3/4 on edges and on pairs
                          at distance 3, 3/8 at distance 2), where P = 4E is 4 times the projection E
                          onto the eigenspace of -2 (called Pi in the paper), so J - 2D' = 3E is
                          positive semidefinite; also an exact certificate that J - 2D = (3/4)(P + A_3)
                          is a positive semidefinite plus a nonnegative matrix for the metric D with 3/8
                          on all non-edges, and the odd girth 5 of the auxiliary graph of the triangle
                          equalities.
  a5_bridged_cubic_L.py   L(Lambda(X)) = 64/3 for the other cubic graph of class two on ten vertices
                          (two copies of K4 with one edge subdivided, joined by an edge between the two
                          subdivision vertices), attained only at the permutations of (12,8,8); next
                          value 169/8.  About 10 s.  Exits 1 if a value differs.
  a6_johnson_j73.py       J(7,3): no map to three classes gives all 21 pair cliques the profile (2,2,1)
                          (class 3 must be a Fano plane, fixed up to symmetry; exhaustive search over
                          the rest), and kappa_m(J(7,3)) = 525/4 via the metric 5/8, 5/12 with
                          J - 2D = (5/2) times a projection.  Exits 1 if a check fails.

colour/    Checks for the subsection on triangle decompositions and 3-colourability (end of the
           subsection "Random graphs and clique decompositions").  Standard library only, exact
           arithmetic; README_colour.txt describes both scripts.
  verify_colour.py        the computer-search claim at the end of the subsection: for the Petersen
                          graph, the two Blanusa snarks, the flower snarks J5, J7, J9 and the bridged
                          10-vertex graph (exactly these seven), each stored graph is isomorphic to
                          the graph built from its definition (backtracking; |Aut| also checked), is
                          cubic and not 3-edge-colourable, and the stored map (colour_maps.json) has
                          weights (n+2, n-2, n-2) on the line graph.  Exits 1 if a check fails.
  verify_uniform_gap_constants.py   the numerical constants in the proof of the uniform-gap
                          proposition (gap 10^-6), in exact rational arithmetic.  Exits nonzero
                          if a check fails.
  verify_resistance.py    checks for the resistance proposition and its corollaries (after the
                          uniform-gap proposition): monotonicity of omega, the resistance and
                          9n/4 - omega(w) for the seven graphs of colour_maps.json, the extension
                          step, the reduction beta(G) = mono_3(H) and the octahedron gadget of the
                          hardness corollary (exhaustive or seeded random instances, exact
                          arithmetic).  Exits nonzero if a check fails.

cbar/      Box certificates for the odd-cycle complements C7bar, C9bar, C11bar,
           C13bar, C15bar and for K1v(K3+K2), with two verifiers.
  r53_verify.py     Verifier for one certificate file. (It reads the graph of a
                    small certificate from the copy of r13_certificates.json kept next to it.)
                    - header: graph, frame, normalised longest edge e*, root box
                      [0, graph distance] on every frame coordinate;
                    - guillotine tiling of the root box, and the volume identity;
                    - for every leaf, each row is rebuilt from its label and checked
                      to be a valid CAT(0) four-point row (triangle, Ptolemy with
                      McCormick bounds, Ptolemy difference form, Berg-Nikolaev, book);
                      then the weak-duality bound <= 0 is checked in exact arithmetic.
  r53_assemble.py   Runs r53_verify.py on every file of a graph and checks that every
                    edge orbit of the automorphism group (computed by backtracking)
                    is covered by one file. That file certifies the case "e* is a
                    longest edge, d(e*) = 1".
  independent/check_independent.py
                    A second checker written from the definitions only. It shares no
                    code with r53_*.py: own automorphisms, own L(G), own row
                    derivations, own tiling check.
                    It covers C7bar, C9bar, C11bar, C13bar, C15bar, K1K3K2 and the
                    nine graphs of box6/ (selected with the environment variable
                    R63_GRAPH).
                    (r63_check.py, r63_check_graph.py and r63c_check.py are the
                    original audit versions.)
  Notes on the file format. The bounds d(e) <= 1 for edges e and d(e*) = 1 are
  stored as bounds on the variables, not as rows. Each linear program also has an
  auxiliary slack variable s in [0, 10^4] with objective coefficient -1000, which
  enters every row except the mass rows with coefficient -1. At every admissible
  point s = 0 is feasible, so the weak-duality bound with s included still proves
  the inequality; both verifiers treat s like any other bounded variable.
  certs/*.jsonl.xz  The certificate trees: one JSON object per line, header first.
      C7bar  : 2 files, 119 leaves   (L = 81/8)
      C9bar  : 3 files, 737 leaves   (L = 363/20)
      C11bar : 4 files, 1495 leaves  (L = 169/6)
      C13bar : 5 files, 2906 leaves  (L = 1125/28)
      C15bar : 6 files, 11764 leaves (L = 867/16)
      K1K3K2 : 4 files, 39417 leaves (L = 49/8)

census7/   Connected graphs on seven vertices (Theorem on graphs with seven vertices, twin lemma and remark on the
           open graphs, Section "Graphs on seven vertices").
  r42_certificates.json   the 853 connected graphs on 7 vertices (edge lists, graph6 codes, L, maxcut, status), with
      an exact identity of the census6/ form for each of the 708 "certified" graphs and a witness for each of the 101
      "gap" graphs; r42_verify.py (needs sympy) checks the census, L, maxcut, every identity and every witness.
  census7_partition.json, check_partition.py   the partition of the 853 graphs used in the theorem (752 metric, 59 box,
      C7bar, 3 by subadditivity, 11 by the corollary on graphs with a vertex of degree two, 27 open) and its
      standard-library check.
  box/   certificate trees for 59 graphs: 386 files, 17168 leaves; 16 graphs are certified through their weighted
      false-twin quotient; Ptolemaic rows only for 55 graphs, CAT(0) rows in some leaves for G7.30, G7.40, G7.145 and
      G7.382 (LIST_box.txt). run_census7_box.sh checks them with r53_verify.py and r53_assemble.py (copies of the
      cbar/ versions), and box/independent/check_census7_box.py (needs numpy) is a second checker written separately.
  Details in census7/README_census7.txt.

thmG/      Graphs with an odd cycle (theorem and corollary at the start of the section "Graphs on seven vertices").
  Window certificates (JSON, exact rationals) for the localized functional along an odd cycle, valid for every number
  of edges, checked by two exact verifiers (need sympy): r39_verify.py (the 14 windows for cycles of length >= 9 and
  the 23 certificates of C5 and C7) and r43_verify.py (all 90 leaf certificates, the coverage of the sign patterns,
  the full functional on explicit graphs, and deliberate mutations). run_thmG.sh runs both. notes/ contains the
  complete proof as working notes, and audit/ two independent audits (both: no error found).
  Details in thmG/README_thmG.txt.

disc3/     Box certificates for the three disconnected graphs of the corollary on graphs with at most six vertices:
           K3+K2, K3+P3 and paw+K2.
  For each, sum_E d <= L(G) C(d) for every Ptolemaic pseudometric, with triangle and Ptolemy rows only. Since the
  graph distance is infinite between components, a diameter pair is normalized to 1 instead of a longest edge: every
  distance lies in [0,1], the root box is [0,1] in every coordinate, and each orbit of the automorphism group on pairs
  of vertices (edges and non-edges) is one case. 16 files, 318 leaves. r53_verify.py (from cbar/) checks every file,
  and disc3_cover.py checks that every pair orbit has a file. independent/check_disc3_independent.py (standard
  library) is a second checker written separately, sharing no code with r53_verify.py: own tiling check (volume and
  pairwise disjoint interiors), own triangle propagation, own row derivations, own automorphism orbits; recorded
  output in independent/check_disc3_independent_output.txt. Details in disc3/README_disc3.txt.

Change to cbar/r53_verify.py (version 5). Compared with version 4, the verifier
  - rejects McCormick rows whose two factors are the same distance (version 4 evaluated such a row incorrectly;
    no shipped certificate contains one);
  - accepts in each file only the rows its configuration declares (use = T, P, PD, B, CN), besides the McCormick,
    mass and square-bound rows, which are valid in every case;
  - knows the three graphs of disc3/.
  The normalization by a diameter pair (cap = diam), with root box [0,1] in every coordinate, which disc3/ uses, was
  already supported by version 4. All certificate files of cbar/, box6/, census7/ and disc3/ pass version 5.
  disc3/r53_verify_v5.diff is the change against version 4.

conjK/     The CAT(0) counterexample to Conjecture K for G = K1v(K4+K2) (L = 169/20).
  r51_counterexample.py (with r51_exact.py)
      Exact check of the configurations in products of two metric stars. This
      includes the integer instance in T4 x T3 with sum_E d = 9766,
      C(d) = 8356035/7237 and ratio 70676542/8356035 > 169/20.
  r51_verify_integer.py
      A separate sympy check of the integer instance: the distances come from the
      star product, the KKT certificate for C(d) is exact, and -P^T D P is
      positive definite.
  ptolemy_witness_K1K3K2.py
      An exact Ptolemaic (but not CAT(0)) configuration for K1v(K3+K2) with
      sum_E d / C(d) = 6.12627... > 49/8. Every triangle and every Ptolemy
      inequality holds, and a Berg-Nikolaev inequality fails. So triangle and
      Ptolemy rows alone cannot certify K1v(K3+K2); the certificate in cbar/certs
      also uses Berg-Nikolaev and book rows.
  Run from inside conjK/ with "python3 <script>".

All recorded outputs (*_output.txt) are included next to the scripts.


RECORDS (run statistics)
-------
Metric certificates (census6/). Of the 104 identities of the paper, 100 use one
vector lambda and four use two vectors: those for K4 with a pendant edge, K4 with
two pendant edges at one vertex, K4 with a pendant path of length two, and two
triangles joined by an edge. Each identity uses at most 12 triangle
inequalities. The verifier checks all of them in about 15 CPU-seconds.

Box certificates (box6/ and cbar/). For each graph: the number of edge orbits
(one certificate tree each), the number of leaves, the number of leaves whose
certified bound is exactly 0, and the number of leaves that use a difference row
(the lemma on difference rows in the section on the box method).

  graph                                        orbits   leaves   bound 0   difference rows
  C5                                                1       13        13         0
  G5                                                4       39        21         0
  net                                               2       24         7         0
  C5 with a pendant edge                            4       66        53         0
  triangle with a pendant path of length 3          5       64        33         0
  G5 with a pendant edge                            4       52        24         0
  bowtie with a pendant edge                        6      101        65         1
  K1v(K4-e) with a pendant edge                     5       52        25         0
  K5 with a pendant edge                            3      505       142        20
  K1v(K3+K2)                                        4    39417      1572      7924
  C7bar                                             2      119        40         0
  C9bar                                             3      737        72        50
  C11bar                                            4     1495       104       531
  C13bar                                            5     2906       150      1394
  C15bar                                            6    11764       185      8423

  By orbit, in the order of the cyclic distance 2, 3, ... of the normalized edge,
  the trees have 46 and 73 leaves for C7bar; 157, 248 and 332 for C9bar;
  189, 321, 440 and 545 for C11bar; 220, 412, 595, 758 and 921 for C13bar; and
  750, 2192, 2504, 1814, 2318 and 2186 for C15bar.

  A few leaves contain no pseudometric and carry no certificate: one each for C5
  with a pendant edge and for the triangle with a pendant path of length 3, 22
  for K5 with a pendant edge, 126 for K1v(K3+K2), 5 for C13bar and 282 for
  C15bar. For K1v(K3+K2) the Berg-Nikolaev rows occur in between 3% and 23% of
  the leaves of each tree, and book rows in a similar proportion.

Running times. The searches that produced the box certificates took at most a
few CPU-minutes per graph for the first nine graphs of the table, except K5 with
a pendant edge (about 50 CPU-minutes). They took about 8 CPU-hours for
K1v(K3+K2), roughly 30 CPU-hours for C11bar, roughly 60 CPU-hours for C13bar
and roughly 350 CPU-hours for C15bar. Checking all certificates of the section
with both verifiers takes about 50 minutes on 8 cores. run_all.sh runs the
checks one after another; the complete run recorded in run_all_output.txt took
about 80 minutes.
