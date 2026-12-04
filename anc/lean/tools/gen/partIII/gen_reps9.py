"""Print the q = 9 profile class representatives used by the programs (gen_c9_mats.py / gen_missing.py:
a = L[i][0], b = L[j][0] for i <= j), from out18m/c9_classes.json, as a Lean list; also checks properties."""
import json, hashlib, sys, itertools
fn = sys.argv[1]
raw = open(fn, 'rb').read()
L = json.loads(raw)
print("-- source:", fn, "sha256", hashlib.sha256(raw).hexdigest())
def canon(a, q):
    return min(tuple(a[(r - j) % q] if f else a[(r + j) % q] for j in range(q)) for r in range(q) for f in (0, 1))
def profiles(q, n, N, cap):
    out = []
    for t in itertools.product(range(cap + 1), repeat=q):
        if sum(t) == N and all(sum(t[(j + u) % q] for u in range(n)) <= cap for j in range(q)): out.append(t)
    return out
q, n = 9, 4
reps = [tuple(c[0]) for c in L]
assert len(reps) == 35 and all(sum(r) == 17 for r in reps)
assert all(canon(r, q) == r for r in reps), "not lexmin"
P = profiles(q, n, 17, 8)
cls = set(canon(a, q) for a in P)
print("-- profiles", len(P), "classes", len(cls), "reps == classes:", cls == set(reps))
print("-- F values", [c[1] for c in L])
print("[" + ",\n ".join("[" + ", ".join(map(str, r)) + "]" for r in reps) + "]")
# q = 7 check
q7 = [(2,2,2,4,2,2,4),(2,2,3,3,2,2,4),(2,2,3,3,2,3,3),(2,3,2,3,2,3,3)]
P7 = profiles(7, 3, 18, 8)
c7 = set(canon(a, 7) for a in P7)
print("-- q7 profiles", len(P7), "classes", len(c7), "reps lexmin", all(canon(r,7)==r for r in q7), "reps == classes", c7 == set(q7), "sorted", q7 == sorted(q7))
