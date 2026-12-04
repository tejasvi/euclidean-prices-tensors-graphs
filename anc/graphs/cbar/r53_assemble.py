"""R53 theorem assembly: Conjecture K (sum w d <= L C(d) on every CAT(0) configuration) for a graph from verified
certificate files.

Usage: r53_assemble.py TARGET QUOTIENT FILE [FILE ...]
  TARGET   the graph to prove (e.g. G7.65, or K1K3K2)
  QUOTIENT the weighted graph actually certified (e.g. G7.65q = false-twin quotient of G7.65; or the same name)
Checks:
 1. (if TARGET != QUOTIENT) QUOTIENT is obtained from TARGET by merging classes of false twins (non-adjacent
    vertices with equal neighbourhoods), weights adding; and L(QUOTIENT) = L(TARGET) (exact).  By the Twin Reduction
    (Twin Reduction) K for QUOTIENT implies K for TARGET. All certificates shipped here have TARGET = QUOTIENT.
 2. Every edge orbit of Aut(QUOTIENT) (weighted automorphisms, by backtracking) has a representative e* for which one of
    the files certifies the case 'e* is a longest edge, d(e*) = 1' (cap = edge, enorm = e*), and that file passes the
    independent verifier r53_verify.py.  Together with scaling and the trivial case 'all edges have length 0', this
    covers every configuration.
"""
import sys, os, json, itertools
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r53_verify as RV


def false_twin_classes(n, W):
    nb = {v: frozenset(u for u in range(n) if W.get(tuple(sorted((u, v))), 0)) for v in range(n)}
    cls = {}
    for v in range(n):
        cls.setdefault(nb[v], []).append(v)
    return [c for c in cls.values() if len(c) > 1 and all(W.get(tuple(sorted((a, b))), 0) == 0
                                                         for a, b in itertools.combinations(c, 2))]


def quotient(n, W, classes):
    rep = list(range(n))
    for c in classes:
        for v in c: rep[v] = min(c)
    keep = sorted(set(rep)); lab = {v: i for i, v in enumerate(keep)}
    Q = {}
    for (u, v), w in W.items():
        if not w: continue
        a, b = sorted((lab[rep[u]], lab[rep[v]]))
        Q[(a, b)] = Q.get((a, b), 0) + w
    return len(keep), Q


def autos(n, W):
    """all weight-preserving permutations p (W(p(u), p(v)) = W(u, v) for all pairs), by backtracking: the image of
    vertex k is chosen after those of 0..k-1, consistently with all pairs among them (brute force over n! permutations
    is infeasible for n = 13)."""
    def w(u, v): return W.get((min(u, v), max(u, v)), 0)
    out = []
    def extend(p):
        k = len(p)
        if k == n: out.append(tuple(p)); return
        for c in range(n):
            if c in p: continue
            if all(w(k, i) == w(c, p[i]) for i in range(k)):
                extend(p + [c])
    extend([])
    return out


def main():
    target, qname = sys.argv[1], sys.argv[2]; files = sys.argv[3:]
    ok = True
    nq, Wq = RV.build_graph(qname)
    Lq = RV.L_of(nq, Wq)
    if target != qname:
        n, W = RV.build_graph(target)
        cls = false_twin_classes(n, W)
        n2, Q2 = quotient(n, W, cls)
        same = (n2 == nq and {k: v for k, v in Q2.items() if v} == {k: v for k, v in Wq.items() if v})
        Lt = RV.L_of(n, W)
        print(f"{target}: n={n}, L={Lt}; false-twin classes {cls}; quotient equals {qname}: {same}; "
              f"L({qname}) = {Lq} equal: {Lt == Lq}")
        ok &= same and Lt == Lq
    A = autos(nq, Wq)
    E = sorted(k for k, v in Wq.items() if v)
    orbits = []; seen = set()
    for e in E:
        if e in seen: continue
        o = sorted({tuple(sorted((p[e[0]], p[e[1]]))) for p in A}); seen |= set(o); orbits.append(o)
    print(f"{qname}: |Aut| = {len(A)}, edge orbits {[''.join(map(str, o[0])) + '(' + str(len(o)) + ')' for o in orbits]}")
    cover = {}
    for fn in files:
        head = json.loads(open(fn).readline())
        cfg = head['config']
        if cfg['graph'] != qname or cfg['cap'] != 'edge':
            print("   skip", fn); continue
        good = RV.verify_file(fn)
        e = tuple(sorted(cfg['enorm']))
        if good: cover[e] = fn
    for o in orbits:
        hit = [e for e in o if e in cover]
        print(f"   orbit {o}: {'covered by ' + os.path.basename(cover[hit[0]]) if hit else 'NOT COVERED'}")
        ok &= bool(hit)
    print(f"RESULT: Conjecture K for {target} {'PROVED (computer-assisted, rigorous)' if ok else 'NOT established'}")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
