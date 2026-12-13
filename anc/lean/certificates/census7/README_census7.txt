census7/   Connected graphs on seven vertices (Theorem 8.34, Lemma 8.33, Remark 8.35).
           Graph G7.k is record k of r42_certificates.json (fields gid "7.k", edge list E, graph6 code g6).

  r42_certificates.json   853 records, one per connected graph on 7 vertices: edge list, graph6 code, L(G), maxcut,
      status (bipartite / certified / gap), and for "certified" graphs an exact identity of the same form as in
      census6/ (one to five probability vectors lambda, triangle inequalities, nonnegative multipliers). For the 101
      "gap" graphs the record holds a pseudometric witness with sum_E d > L(G) C(d), so no identity of this form
      exists for them. (The field "lower" names the route of the lower bound tau >= L: the flattening when L = maxcut,
      else rectangular matrix multiplication, hypothesis (H13).)
  r42_verify.py   (needs sympy) checks:
      - the census: the graph6 codes decode to the edge lists; the 853 graphs are connected and pairwise
        non-isomorphic (canonical forms over all 7! relabellings), which is the number of connected graphs;
      - L(G) by enumeration of all 3-colourings, and maxcut;
      - every identity as a sympy polynomial identity, and an independent exact LP whose optimum must equal L;
      - for the gap graphs, the witness (exact C(d)).
    Recorded output: r42_verify_output.txt (about 2 minutes).
  census7_partition.json   the partition of the 853 graphs used in the theorem:
      metric (752: status bipartite or certified; part (i)), box (59; part (ii)), cbar7 (G7.816), subadditivity
      (G7.27, G7.225, G7.768), degree_two (the eleven graphs of Corollary 8.32, see thmG/), and the 27
      open graphs of Remark 8.35, in two groups.
  check_partition.py   (standard library) checks that the parts are disjoint and cover all 853 graphs, that the
      metric part is exactly the graphs with status bipartite or certified, that G7.816 is the complement of the
      7-cycle, the edge partitions of G7.27, G7.225 (net + edge) and G7.768 (net + K4) with maxcut = L, and the
      degree-2 vertex (whose deletion leaves a bipartite graph) and L = |E| - 1 + 1/(4(|E| - 2)) of the eleven
      graphs of the part degree_two. For box/ it checks one certificate file per
      listed case, the configuration of every file (graph, cap = edge, frame = e*, no symmetry chains), the class
      column against the rows each file declares (Ptolemaic: within T, P, PD), and the leaf counts.
    Recorded output: check_partition_output.txt.

census7/box/   Box certificates for the 59 graphs of part (ii); same format as cbar/.
  LIST_box.txt   graph, certified graph (suffix q: the weighted false-twin quotient of Lemma 8.33),
      L, number of cases, leaves, and the class covered: Ptolemaic pseudometrics for 55 graphs, configurations in
      CAT(0) spaces for G7.30, G7.40, G7.145 and G7.382 (their trees use rows (R3) in some leaves).
      In total 386 files and 17168 leaves. Every file uses the frame F = e* and no symmetry chains.
  certs/<certified>_F<e>_e<e>_edge.jsonl.xz   one file per edge orbit; SHA256SUMS_uncompressed.txt.
  r53_verify.py, r53_assemble.py   the verifiers of cbar/ (standard library); r53_verify.py is the version with the
      row-permission check (each file may use only the rows its configuration declares) and the rejection of
      McCormick rows with a repeated coordinate. r53_assemble.py checks the twin quotient and L(Q) = L(G) (exact),
      the edge orbits of Aut(Q), and every file with r53_verify.py, which checks every leaf in exact arithmetic and
      the tiling of the root box. (Its docstring says that all certificates in cbar/ have TARGET = QUOTIENT; here 16
      graphs are certified through their quotients.) The linear program in r53_verify.py has an extra slack variable
      s in [0, 10^4] with objective coefficient -1000; it can only raise the computed bound.
  r42_gap_analysis.json   edge lists and false-twin classes of the 101 gap graphs (read by r53_verify.py; the edge
      lists agree with r42_certificates.json).
  run_census7_box.sh [WORKDIR]   decompresses the certificates, checks their SHA-256 sums and runs r53_assemble.py
      for every graph of LIST_box.txt. Recorded output: run_census7_box_output.txt (about 1 minute).
  independent/check_census7_box.py   a second checker, written separately from the definitions (needs numpy; runs
      NPROC worker processes): L and the quotient, the weighted edge orbits, the file and leaf counts of
      LIST_box.txt, the tiling, and every leaf (own enclosure, rows rebuilt from their labels and permitted by the
      class in LIST_box.txt, the weak-duality bound in exact arithmetic, without the slack variable). Run it after
      run_census7_box.sh:
        python3 check_census7_box.py ../../r42_certificates.json ../LIST_box.txt ../_work out.json 4
      Recorded output: check_census7_box_output.txt (about 15 seconds with 4 processes).
