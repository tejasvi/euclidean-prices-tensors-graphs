#!/usr/bin/env python3
"""Exact verifier for the computer-search claim at the end of Section 8.6.

The file colour_maps.json must contain exactly the seven graphs Petersen, Blanusa-aut4, Blanusa-aut8, J5, J7, J9 and
bridged10. For each of them this script, using only the standard library and exact rational arithmetic, checks:
  0. the stored graph is isomorphic to the graph built here from its definition (exhaustive backtracking), and its
     automorphism group has the stated order:
       Petersen      the Kneser graph K(5,2): 2-subsets of {0,...,4}, adjacent when disjoint; |Aut| = 120;
       Blanusa-aut4  the dot product P.P (Isaacs) in which the two removed edges of the first copy are at distance 1;
       Blanusa-aut8  the same with the two removed edges at distance 2.  Dot product: remove two independent edges
                     ab, cd from a copy of P and two adjacent vertices x, y from a second copy, then join a, b to the
                     other two neighbours of x and c, d to the other two neighbours of y.  |Aut| = 4 and 8;
       J5, J7, J9    the flower snarks of Isaacs: stars a_i b_i, a_i c_i, a_i d_i (i mod k), the k-cycle b_0...b_{k-1},
                     and the 2k-cycle c_0...c_{k-1} d_0...d_{k-1}; |Aut| = 20, 28, 36;
       bridged10     two copies of K_4 with one edge subdivided, joined by an edge between the two subdivision
                     vertices; |Aut| = 32;
  1. X is a simple cubic graph;
  2. X is not 3-edge-colourable (exhaustive backtracking);
  3. the stored map E(X) -> {0,1,2} leaves exactly two vertices whose three edges do not receive three distinct
     colours, both with two edges of a colour i and one edge of a colour j (same i, j at both);
  4. the weights w(pi) of the induced map V(Lambda(X)) -> {0,1,2} on the line graph are (n+2, n-2, n-2) up to order,
     and omega(w) = (3n+2)^2/(4(n+2)) = 9n/4 - (3n-2)/(2(n+2)), computed exactly from the definition of L in
     Section 8.1.
It prints one line per graph, ending in PASS or FAIL, and then ALL CHECKS PASSED or SOME CHECK FAILED.
Exit status 0 if every check passes, 1 otherwise.
"""
import json, sys, itertools, os
from fractions import Fraction as Fr

def omega(x, y, z):
    x, y, z = Fr(x), Fr(y), Fr(z)
    a, b, c = sorted([x, y, z], reverse=True)
    if (a + b) * c > a * b:
        return (x * y + y * z + z * x) ** 2 / (4 * x * y * z)
    return a + b

def simple_cubic(n, E):
    deg = [0] * n
    seen = set()
    for u, v in E:
        if u == v or (min(u, v), max(u, v)) in seen:
            return False
        seen.add((min(u, v), max(u, v)))
        deg[u] += 1; deg[v] += 1
    return all(x == 3 for x in deg)

def three_edge_colourable(n, E):
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(E):
        inc[u].append(i); inc[v].append(i)
    col = [-1] * len(E)
    sys.setrecursionlimit(10000)
    def ok(i, c):
        u, v = E[i]
        return all(col[j] != c for j in inc[u] + inc[v] if j != i)
    def bt(k):
        if k == len(E):
            return True
        for c in range(3):
            if ok(k, c):
                col[k] = c
                if bt(k + 1):
                    return True
                col[k] = -1
        return False
    col[0] = 0          # colours are interchangeable
    return bt(1)

EXPECTED_KEYS = ['Petersen', 'Blanusa-aut4', 'Blanusa-aut8', 'J5', 'J7', 'J9', 'bridged10']

def adjacency(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E:
        adj[u].add(v); adj[v].add(u)
    return adj

def petersen_def():
    V = [frozenset(c) for c in itertools.combinations(range(5), 2)]
    idx = {v: i for i, v in enumerate(V)}
    return len(V), [(idx[a], idx[b]) for a, b in itertools.combinations(V, 2) if not (a & b)]

def flower_def(k):
    a = lambda i: 4 * (i % k); b = lambda i: 4 * (i % k) + 1
    c = lambda i: 4 * (i % k) + 2; d = lambda i: 4 * (i % k) + 3
    E = []
    for i in range(k):
        E += [(a(i), b(i)), (a(i), c(i)), (a(i), d(i)), (b(i), b(i + 1))]
    cyc = [c(i) for i in range(k)] + [d(i) for i in range(k)]
    E += [(cyc[j], cyc[(j + 1) % (2 * k)]) for j in range(2 * k)]
    return 4 * k, E

def bridged_def():
    E = []
    for off in (0, 5):
        E += [(off + i, off + j) for i, j in itertools.combinations(range(4), 2) if (i, j) != (0, 1)]
        E += [(off, off + 4), (off + 1, off + 4)]       # the edge (off, off+1) of K_4 subdivided by off+4
    return 10, E + [(4, 9)]

def edge_distance(adj, e, f):
    best = None
    for s in e:
        dist = {s: 0}; queue = [s]
        for x in queue:
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1; queue.append(y)
        m = min(dist[t] for t in f)
        best = m if best is None else min(best, m)
    return best

def blanusa_def(distance):
    nG, EG = petersen_def(); adjG = adjacency(nG, EG)
    EGs = sorted(tuple(sorted(e)) for e in EG)
    ab = EGs[0]
    cd = next(f for f in EGs if not set(f) & set(ab) and edge_distance(adjG, ab, f) == distance)
    nH, EH = petersen_def(); adjH = adjacency(nH, EH)
    x, y = sorted(tuple(sorted(e)) for e in EH)[0]
    x1, x2 = sorted(adjH[x] - {y}); y1, y2 = sorted(adjH[y] - {x})
    keep = [v for v in range(nH) if v not in (x, y)]
    mp = {v: nG + i for i, v in enumerate(keep)}
    E = [e for e in EGs if e not in (ab, cd)]
    E += [(mp[u], mp[v]) for u, v in EH if u not in (x, y) and v not in (x, y)]
    (a, b), (c, d) = ab, cd
    E += [(a, mp[x1]), (b, mp[x2]), (c, mp[y1]), (d, mp[y2])]
    return nG + nH - 2, E

DEFINITIONS = {'Petersen': petersen_def, 'Blanusa-aut4': lambda: blanusa_def(1), 'Blanusa-aut8': lambda: blanusa_def(2),
               'J5': lambda: flower_def(5), 'J7': lambda: flower_def(7), 'J9': lambda: flower_def(9),
               'bridged10': bridged_def}
EXPECTED_AUT = {'Petersen': 120, 'Blanusa-aut4': 4, 'Blanusa-aut8': 8, 'J5': 20, 'J7': 28, 'J9': 36, 'bridged10': 32}

def count_isomorphisms(n1, E1, n2, E2, first_only=False):
    """number of isomorphisms from (n1, E1) to (n2, E2), both connected graphs (exhaustive backtracking along a
    breadth-first order of the first graph); with first_only, 1 if one exists and 0 otherwise"""
    if n1 != n2 or len(E1) != len(E2):
        return 0
    A1, A2 = adjacency(n1, E1), adjacency(n2, E2)
    order, parent = [0], {0: None}
    for x in order:
        for y in sorted(A1[x]):
            if y not in parent:
                parent[y] = x; order.append(y)
    if len(order) != n1:
        raise ValueError('graph not connected')
    phi, used, count = {}, set(), [0]
    def extend(k):
        if k == n1:
            count[0] += 1
            return first_only
        v = order[k]
        cands = range(n2) if parent[v] is None else sorted(A2[phi[parent[v]]] - used)
        for w in cands:
            if w in used:
                continue
            if all(u not in phi or phi[u] in A2[w] for u in A1[v]):
                phi[v] = w; used.add(w)
                if extend(k + 1):
                    return True
                del phi[v]; used.discard(w)
        return False
    extend(0)
    return count[0]

# number of 5-cycles: an isomorphism invariant that tells the listed graphs apart
# (Petersen 12; Blanusa snarks 10 (|Aut| = 4) and 8 (|Aut| = 8)); see EXPECTED_PENTAGONS
EXPECTED_PENTAGONS = {'Petersen': 12, 'Blanusa-aut4': 10, 'Blanusa-aut8': 8}

def pentagons(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E:
        adj[u].add(v); adj[v].add(u)
    cyc = set()
    for a in range(n):
        for b in adj[a]:
            for c in adj[b] - {a}:
                for d in adj[c] - {a, b}:
                    for e in adj[d] - {a, b, c}:
                        if a in adj[e]:
                            cyc.add(frozenset([(min(a, b), max(a, b)), (min(b, c), max(b, c)), (min(c, d), max(c, d)),
                                               (min(d, e), max(d, e)), (min(e, a), max(e, a))]))
    return len(cyc)

def check(name, rec):
    n, E, col = rec['n'], [tuple(e) for e in rec['edges']], rec['colours']
    msgs = []
    n0, E0 = DEFINITIONS[name]()
    iso = count_isomorphisms(n, E, n0, E0, first_only=True) == 1
    if not iso:
        msgs.append('not isomorphic to the graph built from its definition')
    aut = count_isomorphisms(n, E, n, E)
    if aut != EXPECTED_AUT[name]:
        msgs.append(f'|Aut| = {aut}, expected {EXPECTED_AUT[name]}')
    pc = pentagons(n, E)
    if name in EXPECTED_PENTAGONS and pc != EXPECTED_PENTAGONS[name]:
        msgs.append(f'{pc} pentagons, expected {EXPECTED_PENTAGONS[name]}')
    if not simple_cubic(n, E):
        msgs.append('not a simple cubic graph')
    if three_edge_colourable(n, E):
        msgs.append('graph IS 3-edge-colourable')
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(E):
        inc[u].append(i); inc[v].append(i)
    bad = []
    for v in range(n):
        cs = sorted(col[i] for i in inc[v])
        if len(set(cs)) < 3:
            bad.append((v, cs))
    types = set()
    for v, cs in bad:
        if len(set(cs)) != 2:
            msgs.append(f'bad vertex {v} has colours {cs}')
        else:
            i = max(set(cs), key=cs.count); j = (set(cs) - {i}).pop()
            types.add((i, j))
    if len(bad) != 2 or len(types) != 1:
        msgs.append(f'{len(bad)} bad vertices with types {types}')
    # weights on the line graph: pairs of adjacent edges (sharing a vertex) with different colours
    w = {(0, 1): 0, (0, 2): 0, (1, 2): 0}
    for v in range(n):
        for i, j in itertools.combinations(inc[v], 2):
            a, b = sorted((col[i], col[j]))
            if a != b:
                w[(a, b)] += 1
    W = sorted(w.values())
    if W != [n - 2, n - 2, n + 2]:
        msgs.append(f'weights {W}')
    om = omega(*w.values())
    target = Fr((3 * n + 2) ** 2, 4 * (n + 2))
    if om != target or target != Fr(9 * n, 4) - Fr(3 * n - 2, 2 * (n + 2)):
        msgs.append(f'omega {om} != {target}')
    status = 'PASS' if not msgs else 'FAIL: ' + '; '.join(msgs)
    print(f'{name:12s} n={n:2d}  definition={"yes" if iso else "NO"}  |Aut|={aut:3d}  pentagons={pc:3d}  '
          f'bad vertices={len(bad)}  weights={W}  omega={om}  {status}')
    return not msgs

def main():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'colour_maps.json')
    data = json.load(open(path))
    ok = True
    if sorted(data) != sorted(EXPECTED_KEYS):
        print(f'colour_maps.json has keys {sorted(data)}, expected exactly {sorted(EXPECTED_KEYS)}'); ok = False
    for name in EXPECTED_KEYS:
        if name in data:
            ok = check(name, data[name]) and ok
    print('ALL CHECKS PASSED' if ok else 'SOME CHECK FAILED')
    sys.exit(0 if ok else 1)

if __name__ == '__main__':
    main()
