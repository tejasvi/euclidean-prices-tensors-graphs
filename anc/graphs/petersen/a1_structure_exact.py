# Exact checks of the structure of the line graph of the Petersen graph (fractions and integers only).
# Petersen built as outer 5-cycle + spokes + inner pentagram (an independent construction).
import itertools
from fractions import Fraction as Fr
from collections import Counter, deque
PE = [(i,(i+1)%5) for i in range(5)] + [(i,i+5) for i in range(5)] + [(5+i,5+(i+2)%5) for i in range(5)]
PE = [tuple(sorted(e)) for e in PE]
assert len(set(PE)) == 15
degP = Counter(v for e in PE for v in e); assert all(degP[v]==3 for v in range(10))
# girth of P
def bfs(adjl, s, n):
    d=[None]*n; d[s]=0; q=deque([s])
    while q:
        u=q.popleft()
        for v in adjl[u]:
            if d[v] is None: d[v]=d[u]+1; q.append(v)
    return d
adjP={v:set() for v in range(10)}
for a,b in PE: adjP[a].add(b); adjP[b].add(a)
# girth: shortest cycle via BFS from each vertex
def girth():
    g=99
    for s in range(10):
        d=[None]*10; par=[None]*10; d[s]=0; q=deque([s])
        while q:
            u=q.popleft()
            for v in adjP[u]:
                if d[v] is None: d[v]=d[u]+1; par[v]=u; q.append(v)
                elif par[u]!=v: g=min(g,d[u]+d[v]+1)
    return g
print("P: 10 vertices, 15 edges, cubic; girth =", girth())
# Line graph Lambda
N=15
adj=[[i!=j and len(set(PE[i])&set(PE[j]))==1 for j in range(N)] for i in range(N)]
adjl={i:[j for j in range(N) if adj[i][j]] for i in range(N)}
E=[(i,j) for i in range(N) for j in range(i+1,N) if adj[i][j]]
print("Lambda: |V|=",N,"|E|=",len(E),"degrees:",sorted(set(len(adjl[i]) for i in range(N))))
dist=[bfs(adjl,s,N) for s in range(N)]
print("distance distribution from each vertex:", sorted(set(tuple(Counter(dist[s]).get(k,0) for k in range(5)) for s in range(N))))
D1=E; D2=[(i,j) for i in range(N) for j in range(i+1,N) if dist[i][j]==2]; D3=[(i,j) for i in range(N) for j in range(i+1,N) if dist[i][j]==3]
print("#pairs at distance 1,2,3:",len(D1),len(D2),len(D3))
key=lambda a,b:(min(a,b),max(a,b))
# triangles
tri=[t for t in itertools.combinations(range(N),3) if adj[t[0]][t[1]] and adj[t[0]][t[2]] and adj[t[1]][t[2]]]
stars=[tuple(sorted(i for i in range(N) if p in PE[i])) for p in range(10)]
print("#triangles =",len(tri),"; triangles == stars:",set(tri)==set(stars))
cov=Counter(key(a,b) for t in tri for a,b in itertools.combinations(t,2))
print("each edge in exactly one triangle:", all(cov[e]==1 for e in E))
cn=Counter(len([w for w in range(N) if adj[u][w] and adj[v][w]]) for (u,v) in D2)
print("common-neighbour counts over distance-2 pairs:", dict(cn))
# bowtie / cross pairs
crossat=Counter(); ncross=[]
for x in range(N):
    nb=adjl[x]; nonadj=[(a,b) for a,b in itertools.combinations(nb,2) if not adj[a][b]]
    adjp=[(a,b) for a,b in itertools.combinations(nb,2) if adj[a][b]]
    ncross.append((len(adjp),len(nonadj)))
    # the two adjacent pairs lie in the two different stars through x
    st=[s for s in stars if x in s]
    assert len(st)==2 and all(any(set(p)<=set(s) for s in st) for p in adjp) and set(map(lambda p: [s for s in st if set(p)<=set(s)][0], adjp))==set(st)
    for p in nonadj: crossat[key(*p)]+=1
print("per vertex (#adjacent nbr pairs, #cross pairs):",set(ncross))
print("every dist-2 pair is a cross pair at exactly one vertex, and cross pairs are dist-2:", set(crossat)==set(D2) and all(crossat[p]==1 for p in D2))
# bowtie value, exact, with random rational distances on the cross pairs
import random
random.seed(1)
for trial in range(5):
    x=random.randrange(N); nb=adjl[x]
    lam={x:Fr(1,3)}; lam.update({u:Fr(1,6) for u in nb})
    d={}
    for (u,v) in E: d[key(u,v)]=Fr(3,4)
    for p in D2+D3: d[p]=Fr(random.randrange(1,100),97)
    tot=sum(lam[u]*lam[v]*d[key(u,v)] for u in lam for v in lam if u!=v)   # ORDERED pairs
    sig=sum(d[key(a,b)] for a,b in itertools.combinations(nb,2) if not adj[a][b])
    assert 2*tot == Fr(5,6)+sig/9, (2*tot, Fr(5,6)+sig/9)
print("bowtie identity 2*sum_{ordered} lam lam d = 5/6 + sigma/9 : verified exactly (5 random rational instances)")
# star value
for s in stars[:1]:
    dd={key(a,b):Fr(random.randrange(1,50),17) for a,b in itertools.combinations(s,2)}
    lam={u:Fr(1,3) for u in s}
    tot=2*sum(lam[u]*lam[v]*dd[key(u,v)] for u in s for v in s if u!=v)
    print("star: 2*sum ordered =", tot, "; (4/9)*S_s =", Fr(4,9)*sum(dd.values()))
# triangle-inequality incidences
W={}
inc=Counter(); ineqs=[]
for (y,y2) in E:
    Ws=[w for w in range(N) if dist[y][w]==2 and dist[y2][w]==2]
    W[(y,y2)]=Ws
    for w in Ws:
        ineqs.append((key(y,w),key(y2,w))); inc[key(y,w)]+=1; inc[key(y2,w)]+=1
print("#w per edge:",set(len(v) for v in W.values()),"; #inequalities:",len(ineqs),"; incidences per dist-2 pair:",set(inc[p] for p in D2), "; only dist-2 pairs occur:", set(inc)<=set(D2))
# exact rank of the 135x60 system
idx={p:k for k,p in enumerate(D2)}
rows=[]; rhs=[]
for (p,q) in ineqs:
    r=[Fr(0)]*60; r[idx[p]]+=1; r[idx[q]]+=1; rows.append(r); rhs.append(Fr(3,4))
ntri=len(rows)
for x in range(N):
    nb=adjl[x]; r=[Fr(0)]*60
    for a,b in itertools.combinations(nb,2):
        if not adj[a][b]: r[idx[key(a,b)]]+=1
    rows.append(r); rhs.append(Fr(3,2))
def rref(M, b=None):
    M=[row[:] + ([b[i]] if b is not None else []) for i,row in enumerate(M)]
    ncol=60; piv=[]; r=0
    for c in range(ncol):
        pr=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if pr is None: continue
        M[r],M[pr]=M[pr],M[r]
        inv=1/M[r][c]; M[r]=[v*inv for v in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*bb for a,bb in zip(M[i],M[r])]
        piv.append(c); r+=1
    return M,piv,r
_,_,rk_tri=rref(rows[:ntri])
_,_,rk_bow=rref(rows[ntri:])
M,piv,rk=rref(rows,rhs)
consistent=all(any(v!=0 for v in M[i][:60]) or M[i][60]==0 for i in range(len(M)))
sol=[M[i][60] for i in range(rk)]
print("exact rank: triangle rows only =",rk_tri,"; bowtie rows only =",rk_bow,"; all 135 rows =",rk,"; consistent:",consistent)
print("unique solution values:", set(sol) if rk==60 else "not unique")
# bipartiteness of the auxiliary graph on the 60 pairs (edges = triangle equalities)
aux={p:set() for p in D2}
for p,q in ineqs: aux[p].add(q); aux[q].add(p)
col={}; bip=True; ncomp=0
for s in D2:
    if s in col: continue
    ncomp+=1; col[s]=0; dq=deque([s])
    while dq:
        u=dq.popleft()
        for v in aux[u]:
            if v not in col: col[v]=1-col[u]; dq.append(v)
            elif col[v]==col[u]: bip=False
print("auxiliary graph: components =",ncomp,"; bipartite =",bip)
# Ptolemy: pairs of edges {ab,cd} with all four cross pairs at distance 2
found=[]
for e,f in itertools.combinations(E,2):
    a,b=e; c,d=f
    if len({a,b,c,d})<4: continue
    if all(dist[u][v]==2 for u in (a,b) for v in (c,d)): found.append((e,f))
print("#unordered pairs of edges with all four cross pairs at distance 2:",len(found))
# what is the structure in P? (shared vertices of the two Lambda-edges)
def sharedP(e): return (set(PE[e[0]])&set(PE[e[1]])).pop()
pp=Counter()
for e,f in found:
    p=sharedP(e); q=sharedP(f); pp[('adjacentP' if q in adjP[p] else 'nonadjP')]+=1
print("  centres of the two stars in P are:",dict(pp))
dab=Fr(3,4); dc=Fr(3,8)
print("Ptolemy at forced values:", dab*dab, "<=", dc*dc+dc*dc, "?", dab*dab<=dc*dc+dc*dc)
# distances among the four points in each found configuration: is it also true that a,b,c,d are distinct and ab,cd are the only edges
print("  all found are induced 2K2:", all(not adj[a][c] and not adj[a][d] and not adj[b][c] and not adj[b][d] for (a,b),(c,d) in found))
# Petersen not 3-edge-colourable: proper 3-colouring of Lambda?
def colourable(k):
    order=list(range(N)); colr=[-1]*N
    def bt(i):
        if i==N: return True
        v=order[i]
        for c in range(k):
            if all(colr[u]!=c for u in adjl[v]): 
                colr[v]=c
                if bt(i+1): return True
                colr[v]=-1
        return False
    return bt(0)
print("Lambda properly 3-colourable (P 3-edge-colourable)?",colourable(3),"; 4-colourable?",colourable(4))
