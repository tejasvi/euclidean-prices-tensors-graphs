Ancillary data for the section "Graph tensors": certificates and verifiers
==========================================================================

All checks are exact (rational arithmetic). Nothing here uses floating point
to accept a certificate.

Requirements
  Python 3.9 or later. r53_verify.py, r53_assemble.py and the conjK/ scripts other
  than r51_verify_integer.py use only the standard library. census6/ and
  conjK/r51_verify_integer.py need sympy. cbar/independent/check_independent.py
  needs numpy and runs up to 8 worker processes (multiprocessing.Pool(8)).
  Every verifier exits with status 1 if any check fails, and run_all.sh stops at
  the first failure.

Terminology
  The scripts print "Conjecture K for G PROVED". Here "Conjecture K for G" means
  the inequality  sum_{e in E(G)} d(e) <= L(G) C(d)  for every configuration of
  V(G) in a CAT(0) space, where C(d) = 2 max_lambda sum_{u,v} lambda_u lambda_v d(u,v).
  For the graphs of box6/ and for C7bar, C9bar, C11bar, C13bar, C15bar the certificates
  prove it for all Ptolemaic pseudometrics.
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
with both verifiers takes about 50 minutes on 8 cores; run_all_output.txt
records a complete run of all checks.
