"""Standalone verifier for the packings in packings/ (no dependencies; run: python3 -I verify_packings.py).
Check 1 (cube labelling): every two vectors differ by +-n (mod q) in some coordinate.
Check 2 (standard labelling, independent code path): map t -> t * n^{-1} (mod q), so that the graph becomes the
complement of the usual cycle (i ~ j iff i - j not in {0, +-1}); then no two vectors may be adjacent-or-equal in
every coordinate.  Also rebuilds the 35-set from its algebraic description R + <g> and compares."""
import itertools, os, sys
here = os.path.dirname(os.path.abspath(__file__))
def load(name):
    return [tuple(map(int, l.split())) for l in open(os.path.join(here, 'packings', name)) if l.strip() and not l.startswith('#')]
def check(P, q):
    n = (q - 1) // 2; inv = pow(n, -1, q)
    c1 = len(set(P)) == len(P) and all(any((a - b) % q in (n, n + 1) for a, b in zip(x, y)) for x, y in itertools.combinations(P, 2))
    S = [tuple((t * inv) % q for t in x) for x in P]
    adj_or_eq = lambda a, b: (a - b) % q not in (1, q - 1)      # complement of the standard q-cycle, plus equality
    c2 = len(set(S)) == len(S) and not any(all(adj_or_eq(a, b) for a, b in zip(x, y)) for x, y in itertools.combinations(S, 2))
    return c1, c2
ok = True
for name, q in [('c7bar_d5_35.txt', 7), ('c7bar_d4_17.txt', 7), ('c9bar_d4_16_1.txt', 9), ('c9bar_d4_16_2.txt', 9), ('c9bar_d4_16_3.txt', 9)]:
    P = load(name); c1, c2 = check(P, q); ok &= c1 and c2
    print(f"{name}: {len(P)} vectors in Z_{q}^{len(P[0])}; check 1 {c1}; check 2 {c2}")
g = (3, 2, 2, 1, 1); R = [(0,0,0,0,0), (0,0,1,0,3), (0,0,3,1,0), (0,3,0,0,1), (0,3,2,1,5)]
alg = sorted(tuple((r[i] + k * g[i]) % 7 for i in range(5)) for r in R for k in range(7))
same = alg == sorted(load('c7bar_d5_35.txt')); ok &= same
print("35-set equals R + <(3,2,2,1,1)>:", same)
print("Theta(coC7) >= 35^(1/5) =", round(35 ** 0.2, 6), "> 17^(1/4) =", round(17 ** 0.25, 6))
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED"); sys.exit(0 if ok else 1)
