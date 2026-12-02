"""End-to-end check of the q=9 reduction chain on known 16-packings (N=16, E<=60 = C(16,2)/2):
for each coordinate pair with E <= 60, normalise profiles to class representatives (dihedral maps of Z_9), order classes,
canonicalise, check that c/cntcanonq lists the matrix and that c/subq (LB=0, CAP=8, WCAP=8) finds a 16-packing."""
import itertools, subprocess, glob
q, n, N, EM = 9, 4, 16, 60
dq = lambda x, y: min((x - y) % q, (y - x) % q)
D = [[((r - j) % q) if f else ((j + r) % q) for j in range(q)] for f in (0, 1) for r in range(q)]
def canon_prof(a): return min((tuple(a[m.index(j)] for j in range(q)), m) for m in D)
prof = set()
def rec(pre):
    if len(pre) == q:
        if sum(pre) == N and all(sum(pre[(j + t) % q] for t in range(n)) <= 8 for j in range(q)): prof.add(tuple(pre))
        return
    if sum(pre) > N or (len(pre) >= n and sum(pre[-n:]) > 8): return
    for v in range(0, 9): rec(pre + [v])
rec([])
reps = sorted(set(canon_prof(a)[0] for a in prof)); cls = {r: i for i, r in enumerate(reps)}
print("16-profiles", len(prof), "classes", len(reps))
allok = True
for f in sorted(glob.glob('out18m/c9/ils16_*.txt')):
    P = [tuple(map(int, t.strip('()').split(','))) for t in open(f).read().split(':', 1)[1].split()]
    for i, j in itertools.combinations(range(4), 2):
        E = sum(1 for p, r in itertools.combinations(P, 2) if dq(p[i], r[i]) <= n - 1 and dq(p[j], r[j]) <= n - 1)
        if E > EM: continue
        k, l = [x for x in range(4) if x not in (i, j)]
        a = [sum(1 for p in P if p[i] == t) for t in range(q)]; b = [sum(1 for p in P if p[j] == t) for t in range(q)]
        ra, ma = canon_prof(a); rb, mb = canon_prof(b)
        pts = [(ma[p[i]], mb[p[j]], p[k], p[l]) for p in P]
        if cls[ra] > cls[rb]: ra, rb = rb, ra; pts = [(y, x, z, w) for (x, y, z, w) in pts]
        M = [0] * (q * q)
        for p in pts: M[q * p[0] + p[1]] += 1
        def stab(p): return [m for m in D if all(p[m[t]] == p[t] for t in range(q))]
        G = [(t, r1, r2) for t in ([0, 1] if ra == rb else [0]) for r1 in stab(ra) for r2 in stab(rb)]
        def act(g, M):
            t, r1, r2 = g; o = [0] * (q * q)
            for x in range(q):
                for y in range(q):
                    if t: o[q * r2[y] + r1[x]] = M[q * x + y]
                    else: o[q * r1[x] + r2[y]] = M[q * x + y]
            return tuple(o)
        Mc = min(act(g, M) for g in G)
        out = subprocess.run(['./c/cntcanonq', '9', str(EM)] + list(map(str, list(ra) + list(rb))), capture_output=True, text=True).stdout
        lst = set(tuple(map(int, s.split()))[1:] for s in out.split('\n') if s.strip())
        r = subprocess.run(['./c/subq', '9', '0', '1', '0', '8', '8'], input=" ".join(map(str, [E] + list(Mc))) + "\n", capture_output=True, text=True).stdout
        ok = Mc in lst and "FOUND 16 verified" in r
        allok &= ok
        print(f"{f.split('/')[-1]} pair ({i},{j}) E={E}: listed={Mc in lst} (list {len(lst)}), solver found={'FOUND 16 verified' in r}")
print("Q9 END-TO-END OK" if allok else "Q9 END-TO-END FAILURE")
