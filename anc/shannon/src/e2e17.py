"""End-to-end check of the reduction chain on the known 17-packing (q=7, N=17, E<=68):
for every coordinate pair (i,j) with E_ij <= 68: normalise profiles of x_i, x_j to class representatives by dihedral
maps (as in the proof), order classes, map the count matrix to its canonical form, check it is listed by c/cntcanonq,
and check c/subq (17-type bounds LB=1, CAP=6, WCAP=8) finds a packing for it."""
import itertools, subprocess
q = 7
P = [tuple(map(int, l.split())) for l in open('pack4d_from35.txt')]
d7 = lambda x, y: min((x - y) % q, (y - x) % q)
def dmaps():
    return [[((r - j) % q) if f else ((j + r) % q) for j in range(q)] for f in (0, 1) for r in range(q)]
def canon_prof(a):
    return min((tuple(a[m.index(j)] for j in range(q)), m) for m in dmaps())   # (profile after map, map)
allprof = set()
def rec(pre):
    if len(pre) == q:
        if sum(pre) == 17 and all(sum(pre[(j + t) % q] for t in range(3)) <= 8 for j in range(q)): allprof.add(tuple(pre))
        return
    if sum(pre) > 17: return
    for v in range(0, 9): rec(pre + [v])
rec([])
reps = sorted(set(canon_prof(a)[0] for a in allprof))
cls = {r: i for i, r in enumerate(reps)}
print("17-profiles:", len(allprof), "classes:", len(reps))
ok_all = True
for i, j in itertools.permutations(range(4), 2):
    E = sum(1 for p, r in itertools.combinations(P, 2) if d7(p[i], r[i]) <= 2 and d7(p[j], r[j]) <= 2)
    if E > 68 or i > j: continue
    # apply dihedral maps so that the profiles of x_i, x_j become class representatives
    a = [sum(1 for p in P if p[i] == t) for t in range(q)]; b = [sum(1 for p in P if p[j] == t) for t in range(q)]
    ra, ma = canon_prof(a); rb, mb = canon_prof(b)
    pts = [(ma[p[i]], mb[p[j]], p[k], p[l]) for p in P for (k, l) in [tuple(x for x in range(4) if x not in (i, j))]]
    if cls[ra] > cls[rb]: ra, rb = rb, ra; pts = [(y, x, z, w) for (x, y, z, w) in pts]
    M = [0] * 49
    for p in pts: M[7 * p[0] + p[1]] += 1
    out = subprocess.run(['./c/cntcanonq', '7', '68'] + list(map(str, list(ra) + list(rb))), capture_output=True, text=True).stdout.split('\n')
    lst = [tuple(map(int, l.split()))[1:] for l in out if l.strip()]
    # canonical form under stabilisers (+transpose if equal): brute force over the 4 dihedral-stabiliser combos
    def stab(p): return [m for m in dmaps() if all(p[m[t]] == p[t] for t in range(q))]
    G = [(t, r1, r2) for t in ([0, 1] if ra == rb else [0]) for r1 in stab(ra) for r2 in stab(rb)]
    def act(g, M):
        t, r1, r2 = g; o = [0] * 49
        for x in range(7):
            for y in range(7):
                if t: o[7 * r2[y] + r1[x]] = M[7 * x + y]
                else: o[7 * r1[x] + r2[y]] = M[7 * x + y]
        return tuple(o)
    Mc = min(act(g, M) for g in G)
    listed = Mc in set(lst)
    line = " ".join(map(str, [E] + list(Mc)))
    r = subprocess.run(['./c/subq', '7', '0', '1', '1', '6', '8'], input=line + "\n", capture_output=True, text=True).stdout
    found = "FOUND 17 verified" in r
    print(f"pair ({i},{j}) E={E} classes ({cls[ra]},{cls[rb]}) list size {len(lst)}: canonical matrix listed={listed}, subq found={found}")
    ok_all &= listed and found
print("END-TO-END OK" if ok_all else "END-TO-END FAILURE")
