graphs/colour/  --  checks for Section 8.6: the computer-search claim at the end of Section 8.6, and the constants
                    in the proof of Proposition 8.25

  verify_colour.py   standard library only, exact arithmetic; reads colour_maps.json; exits 0 iff all checks pass.
  colour_maps.json   for each graph: vertex count, edge list, and an edge map to colours {0,1,2}.

colour_maps.json must contain exactly seven graphs: the Petersen graph, the two Blanusa snarks, the flower snarks
J5, J7, J9 and the 10-vertex graph of Section 8.6 formed by two copies of K_4 with one edge subdivided, joined by an
edge between the two subdivision vertices. For each of them the script first checks, by exhaustive backtracking, that
the stored graph is isomorphic to the graph built from its definition, and computes the order of its automorphism
group:
  Petersen       Kneser graph K(5,2)                                                   |Aut| = 120
  Blanusa-aut4   dot product P.P, the two removed edges of the first copy at distance 1  |Aut| = 4
  Blanusa-aut8   dot product P.P, the two removed edges of the first copy at distance 2  |Aut| = 8
  J5, J7, J9     flower snarks of Isaacs                                               |Aut| = 20, 28, 36
  bridged10      the 10-vertex graph above                                             |Aut| = 32
(The dot product removes two independent edges ab, cd from a copy of P and two adjacent vertices x, y from a second
copy, and joins a, b to the other two neighbours of x and c, d to the other two neighbours of y.)
It then checks that the graph is simple, cubic and not 3-edge-colourable (exhaustive backtracking), and that the
stored map leaves exactly two vertices of the same type (two edges of colour i, one of colour j). Finally it checks
that the induced weights on the line graph are (n+2, n-2, n-2) up to order, and that
omega(w) = (3n+2)^2/(4(n+2)) = 9n/4 - (3n-2)/(2(n+2)), so L(Lambda(X)) >= 9n/4 - (3n-2)/(2(n+2)).
Usage:  python3 verify_colour.py     (one line per graph ending in PASS, then ALL CHECKS PASSED)

  verify_uniform_gap_constants.py   standard library only, exact rational arithmetic: checks the numerical
  constants in the proof of Proposition 8.25 (uniform gap 10^-6) for eps < 10^-6, i.e. sqrt(eps) < 1/1000:
  eta < 0.0021, b < 0.0014, K < 0.141, 4K < 1 - (4/3)eta, 3(1-2K) > 2+b, (3/4)2K < 0.212, 2*0.212 < 3/4 - eta
  (K = 6a + 15b + 18p + 3ab + 3b^2 as in the proof). It also checks, as exact identities on a grid of rationals, the
  two steps that hold for every eps: the row-sum bound (with h = (2/3)sqrt(eps)) and (1 - 4eta/3)^2 >= 1 - 8eta/3.
  Usage:  python3 verify_uniform_gap_constants.py   (exits nonzero if a check fails)

  verify_resistance.py   standard library only, exact rational arithmetic (seeded random instances); reads
  colour_maps.json. Checks for Proposition 8.27 and Corollaries 8.28 and 8.29:
  omega is non-decreasing in each argument (polynomial identity on a grid, continuity across the regime boundary);
  for the seven graphs of colour_maps.json the vertex resistance is 2 and 9n/4 - omega(w) <= 9/2; the extension step
  on random cubic graphs; the reduction beta(G) = mono_3(H) (exhaustive on random graphs); the octahedron gadget
  (exhaustive); and the assembled gadget graphs (simple, triangles partition the edges).
  Usage:  python3 verify_resistance.py   (exits nonzero if a check fails; last line ALL RESISTANCE CHECKS PASSED)
