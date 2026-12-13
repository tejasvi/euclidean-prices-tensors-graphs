#!/usr/bin/env python3
"""Exact checks for Proposition 8.27 and Corollaries 8.28 and 8.29 (Section 8.6).

Standard library only, exact rational arithmetic.
  1. omega (Definition 8.1) is non-decreasing in each argument:
     (a) the partial derivative of F = (xy+yz+zx)^2/(4xyz) in x is S(xy+xz-yz)/(4x^2yz), S = xy+yz+zx: verified as the
         polynomial identity (2(y+z)P - S*yz) * x^2*y*z = P^2 (xy+xz-yz), P = xyz, on a full grid {1..7}^3 (both sides have
         degree <= 3 in each variable, so agreement on the grid proves the identity);
     (b) continuity across (a+b)c = ab: there F = a+b (checked exactly at rational points);
     (c) sanity: omega(w + h e_i) >= omega(w) on a rational grid.
  2. For the seven graphs of colour_maps.json (Petersen, two Blanusa snarks, J5, J7, J9, bridged10): the vertex resistance
     is exactly 2 (X and every X - v are not 3-edge-colourable; the stored map has exactly two conflicting vertices, and
     deleting them leaves a properly coloured graph), so beta(Lambda(X)) = r_v(X) = 2; and
     9n/4 - omega(w) = (3n-2)/(2(n+2)) <= (9/4) * 2, with omega(w) >= (9/4)(n - 2).
  3. The extension step (a proper 3-edge-colouring of X - S extends so that every vertex outside S sees three colours)
     on random cubic graphs and random sets S with X - S 3-edge-colourable.
  4. Corollary 8.29: (a) for the simple reduction (a vertex w_uv on each edge of a simple H), beta(G) equals the
     least number of monochromatic edges of H (exhaustive); (b) the octahedron gadget used for multigraphs: with u, v
     coloured, the least number of non-rainbow triangles among the nine triangles built for an edge uv is 1 if u and v
     have the same colour and 0 otherwise (exhaustive over the 11 new vertices); and a properly coloured octahedron
     gives opposite vertices the same colour; (c) the assembled graph G for random small multigraphs is simple and the
     9|E(H')| listed triangles partition E(G).
Exit status 0 iff all checks pass.
"""
import json, os, sys, random, itertools
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
MAPS = os.path.join(HERE, 'colour_maps.json')

def omega(x, y, z):
    x, y, z = Fr(x), Fr(y), Fr(z)
    a, b, c = sorted([x, y, z], reverse=True)
    if c > 0 and (a + b) * c > a * b:
        return (x * y + y * z + z * x) ** 2 / (4 * x * y * z)
    return a + b

ok = True
def check(cond, msg):
    global ok
    if not cond:
        ok = False
        print('FAIL:', msg)

# 1(a) derivative identity on the full grid {1..7}^3
for x, y, z in itertools.product(range(1, 8), repeat=3):
    S = x * y + y * z + z * x; P = x * y * z
    check((2 * (y + z) * P - S * y * z) * x * x * y * z == P * P * (x * y + x * z - y * z), f'derivative identity at {(x,y,z)}')
# 1(b) continuity across the boundary (a+b)c = ab
for a, b in itertools.product([Fr(k, 3) for k in range(1, 13)], repeat=2):
    if a < b: continue
    c = a * b / (a + b)
    if c > b: continue
    F = (a * b + b * c + c * a) ** 2 / (4 * a * b * c)
    check(F == a + b, f'continuity at {(a,b,c)}')
# 1(c) sanity: monotonicity on a grid
grid = [Fr(k, 2) for k in range(0, 9)]
for x, y, z in itertools.product(grid, repeat=3):
    base = omega(x, y, z)
    for h in (Fr(1, 4), Fr(1, 1)):
        check(omega(x + h, y, z) >= base and omega(x, y + h, z) >= base and omega(x, y, z + h) >= base, f'monotone at {(x,y,z)}')
print('omega monotonicity checks done')

# 2. the seven graphs
def colourable(n, E, removed=frozenset()):
    Es = [e for e in E if e[0] not in removed and e[1] not in removed]
    inc = {}
    for i, (u, v) in enumerate(Es):
        inc.setdefault(u, []).append(i); inc.setdefault(v, []).append(i)
    col = [-1] * len(Es)
    order = sorted(range(len(Es)), key=lambda i: min(Es[i]))
    sys.setrecursionlimit(100000)
    def bt(k):
        if k == len(order): return True
        i = order[k]; u, v = Es[i]
        used = {col[j] for j in inc[u] + inc[v] if col[j] >= 0}
        for c in range(3):
            if c not in used and (k > 0 or c == 0):
                col[i] = c
                if bt(k + 1): return True
                col[i] = -1
        return False
    return bt(0) if Es else True

data = json.load(open(MAPS))
for name, rec in data.items():
    n, E, col = rec['n'], [tuple(e) for e in rec['edges']], rec['colours']
    check(not colourable(n, E), f'{name}: 3-edge-colourable')
    single = all(not colourable(n, E, frozenset([v])) for v in range(n))
    check(single, f'{name}: some X - v is 3-edge-colourable')
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(E):
        inc[u].append(i); inc[v].append(i)
    bad = [v for v in range(n) if len({col[i] for i in inc[v]}) < 3]
    check(len(bad) == 2, f'{name}: {len(bad)} conflicting vertices')
    w = {(0, 1): 0, (0, 2): 0, (1, 2): 0}
    for v in range(n):
        for i, j in itertools.combinations(inc[v], 2):
            a, b = sorted((col[i], col[j]))
            if a != b: w[(a, b)] += 1
    om = omega(*w.values())
    defect = Fr(9 * n, 4) - om
    check(defect == Fr(3 * n - 2, 2 * (n + 2)), f'{name}: defect {defect}')
    check(om >= Fr(9, 4) * (n - 2) and defect <= Fr(9, 4) * 2, f'{name}: resistance bound')
    print(f'{name:12s} n={n:2d}  r_v = beta = 2  9n/4 - omega(w) = {defect} <= 9/2')

# 3. the extension step on random cubic graphs
def random_cubic(n, rng):
    while True:
        pts = [v for v in range(n) for _ in range(3)]
        rng.shuffle(pts)
        E = set(); good = True
        for i in range(0, len(pts), 2):
            u, v = pts[i], pts[i + 1]
            if u == v or (min(u, v), max(u, v)) in E: good = False; break
            E.add((min(u, v), max(u, v)))
        if good: return sorted(E)

def proper_colouring(E):
    inc = {}
    for i, (u, v) in enumerate(E):
        inc.setdefault(u, []).append(i); inc.setdefault(v, []).append(i)
    col = [-1] * len(E)
    def bt(i):
        if i == len(E): return True
        u, v = E[i]
        used = {col[j] for j in inc[u] + inc[v] if col[j] >= 0}
        for c in range(3):
            if c not in used:
                col[i] = c
                if bt(i + 1): return True
                col[i] = -1
        return False
    return col if bt(0) else None

rng = random.Random(20261211)
tests = 0
for trial in range(400):
    n = rng.choice([8, 10, 12, 14, 16])
    E = random_cubic(n, rng)
    S = set(rng.sample(range(n), rng.choice([1, 2, 3, 4])))
    Erest = [e for e in E if e[0] not in S and e[1] not in S]
    c = proper_colouring(Erest)
    if c is None: continue
    colour = {e: c[i] for i, e in enumerate(Erest)}
    for u in range(n):
        if u in S: continue
        mine = [e for e in E if u in e]
        have = {colour[e] for e in mine if e in colour}
        missing = [k for k in range(3) if k not in have]
        for e in mine:
            if e not in colour:
                colour[e] = missing.pop()          # the other end of e lies in S
    for e in E:
        colour.setdefault(e, 0)                    # edges with both ends in S
    badset = {u for u in range(n) if len({colour[e] for e in E if u in e}) < 3}
    check(badset <= S, f'extension: conflicting vertex outside S (n={n})')
    tests += 1
print(f'extension step checked on {tests} random instances')
# 4(a) the simple reduction: beta(G) = least number of monochromatic edges of H (exhaustive over
#    all maps V(G) -> {1,2,3}, for random small H), where G adds a vertex w_uv on each edge uv of H
cnt = 0
for trial in range(60):
    nv = rng.choice([3, 4, 5])
    pairs = list(itertools.combinations(range(nv), 2))
    m = rng.randint(1, min(6, len(pairs)))
    EH = rng.sample(pairs, m)
    NV = nv + m                                            # vertices of G: 0..nv-1, then w_e
    tris = [(u, v, nv + k) for k, (u, v) in enumerate(EH)]
    best_G = min(sum(1 for (a, b, c) in tris if len({col[a], col[b], col[c]}) < 3)
                 for col in itertools.product(range(3), repeat=NV))
    best_H = min(sum(1 for (u, v) in EH if col[u] == col[v]) for col in itertools.product(range(3), repeat=nv))
    check(best_G == best_H, f'reduction: beta(G) = {best_G} != {best_H} for H = {EH}')
    cnt += 1
print(f'reduction beta(G) = mono_3(H) checked exhaustively on {cnt} random graphs H')
# 4(b) the octahedron gadget. Octahedron K_{2,2,2} on parts {0,1},{2,3},{4,5}: edges between different parts. As the line
#      graph of K_4 (vertices = the 6 pairs of {a,b,c,d}), its edges split into 4 triangles (stars of K_4).
pairs4 = [frozenset(p) for p in itertools.combinations('abcd', 2)]       # 6 vertices of Lambda(K_4)
opp = {p: frozenset('abcd') - p for p in pairs4}                         # opposite (non-adjacent) vertex
stars = [[p for p in pairs4 if x in p] for x in 'abcd']                  # the 4 triangles
octa_edges = {frozenset((p, q)) for p, q in itertools.combinations(pairs4, 2) if p & q}
check(len(octa_edges) == 12 and all(len(s3) == 3 for s3 in stars), 'octahedron structure')
check(sorted(len({frozenset((p, q)) for p, q in itertools.combinations(s3, 2)}) for s3 in stars) == [3, 3, 3, 3]
      and set().union(*[{frozenset((p, q)) for p, q in itertools.combinations(s3, 2)} for s3 in stars]) == octa_edges,
      'four stars partition the octahedron edges')
# proper colourings of the octahedron give opposite vertices equal colours
for colv in itertools.product(range(3), repeat=6):
    cmap = dict(zip(pairs4, colv))
    if all(cmap[p] != cmap[q] for e in octa_edges for p, q in [tuple(e)]):
        check(all(cmap[p] == cmap[opp[p]] for p in pairs4), 'proper octahedron colouring with unequal opposite vertices')
# gadget for an edge uv: octahedron A contains u = pair 'ab' (opposite u_e = 'cd'), octahedron B contains v = 'ab' (v_e = 'cd'),
# a triangle on u_e, v_e and a new vertex w (the edge u_e v_e is added). New vertices: 5 in A, 5 in B, and w (11 in total).
others = [p for p in pairs4 if p != frozenset('ab')]
def gadget_min(cu, cv):
    best = 9
    for colA in itertools.product(range(3), repeat=5):
        cA = dict(zip(others, colA)); cA[frozenset('ab')] = cu
        badA = sum(1 for s3 in stars if len({cA[p] for p in s3}) < 3)
        if badA >= best: continue
        for colB in itertools.product(range(3), repeat=5):
            cB = dict(zip(others, colB)); cB[frozenset('ab')] = cv
            badB = sum(1 for s3 in stars if len({cB[p] for p in s3}) < 3)
            if badA + badB >= best: continue
            for cw in range(3):
                tot = badA + badB + (1 if len({cA[frozenset('cd')], cB[frozenset('cd')], cw}) < 3 else 0)
                best = min(best, tot)
    return best
for cu, cv in [(0, 0), (0, 1)]:
    gm = gadget_min(cu, cv)
    check(gm == (1 if cu == cv else 0), f'octahedron gadget minimum {gm} for colours {(cu, cv)}')
print('octahedron gadget: minimum 1 for equal end colours, 0 otherwise; proper octahedra fix opposite vertices')
# 4(c) the assembled graph G for random small multigraphs H': simple, and the 9|E(H')| listed triangles partition E(G)
def assemble(nv, EHm):
    edges, tris, nxt = set(), [], nv
    def add_octa(orig):
        nonlocal nxt
        lab = {frozenset('ab'): orig}
        for p in others:
            lab[p] = nxt; nxt += 1
        for s3 in stars:
            tri = tuple(sorted(lab[p] for p in s3)); tris.append(tri)
            for x, y in itertools.combinations(tri, 2):
                e = (min(x, y), max(x, y))
                if e in edges: return None
                edges.add(e)
        return lab[frozenset('cd')]
    for (u, v) in EHm:
        ue = add_octa(u); ve = add_octa(v)
        if ue is None or ve is None: return None
        w = nxt; nxt += 1
        tri = tuple(sorted((ue, ve, w))); tris.append(tri)
        for x, y in itertools.combinations(tri, 2):
            e = (min(x, y), max(x, y))
            if e in edges: return None
            edges.add(e)
    return nxt, edges, tris
ac = 0
for trial in range(100):
    nv = rng.choice([2, 3, 4, 5])
    pairs_m = list(itertools.combinations(range(nv), 2))
    EHm = [rng.choice(pairs_m) for _ in range(rng.randint(1, 8))]          # multigraph: repeats allowed
    res = assemble(nv, EHm)
    check(res is not None, 'assembled G: an edge would be repeated (not simple / not a partition)')
    if res is None: continue
    NV, edges, tris = res
    covered = [ (min(x, y), max(x, y)) for tri in tris for x, y in itertools.combinations(tri, 2)]
    check(len(covered) == len(set(covered)) == len(edges) and set(covered) == edges and len(tris) == 9 * len(EHm),
          'assembled G: triangles do not partition E(G) or t != 9|E(H\')|')
    check(all(len(set(tri)) == 3 for tri in tris), 'assembled G: degenerate triangle')
    ac += 1
print(f'assembled gadget graph G checked on {ac} random multigraphs: simple, triangles partition E(G), t = 9|E(H\')|')
print('ALL RESISTANCE CHECKS PASSED' if ok else 'SOME CHECK FAILED')
sys.exit(0 if ok else 1)
