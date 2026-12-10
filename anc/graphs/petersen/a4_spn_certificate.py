# Exact SPN certificate for copositivity of J - 2D (D = 3/4 on edges of L(P), 3/8 elsewhere),
# and the odd girth of the auxiliary graph of the triangle equalities (for a human-readable uniqueness argument).
# Notation: E below is the projection onto the eigenspace of -2, called Pi in the proof of Proposition 8.22.
import itertools
from fractions import Fraction as Fr
from collections import deque
PE = [(i,(i+1)%5) for i in range(5)] + [(i,i+5) for i in range(5)] + [(5+i,5+(i+2)%5) for i in range(5)]
PE = [tuple(sorted(e)) for e in PE]
N=15
A=[[1 if (i!=j and len(set(PE[i])&set(PE[j]))==1) else 0 for j in range(N)] for i in range(N)]
def bfs(s):
    d=[None]*N; d[s]=0; q=deque([s])
    while q:
        u=q.popleft()
        for v in range(N):
            if A[u][v] and d[v] is None: d[v]=d[u]+1; q.append(v)
    return d
dist=[bfs(s) for s in range(N)]
I=[[int(i==j) for j in range(N)] for i in range(N)]
A2=[[int(dist[i][j]==2) for j in range(N)] for i in range(N)]
A3=[[int(dist[i][j]==3) for j in range(N)] for i in range(N)]
def mm(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
# 3P = 4I - 2A + A2 - 2A3 (integer matrix)
P3=[[4*I[i][j]-2*A[i][j]+A2[i][j]-2*A3[i][j] for j in range(N)] for i in range(N)]
sq=mm(P3,P3)
print("(3P)^2 == 12*(3P):", all(sq[i][j]==12*P3[i][j] for i in range(N) for j in range(N)), "; trace(3P) =",sum(P3[i][i] for i in range(N)), "-> P has eigenvalues 0 (x10) and 4 (x5), PSD")
# A^2 = 4I + A + A2 (distance-regular relation used to identify P = 4 E_{-2})
AA=mm(A,A); print("A^2 == 4I + A + A2:", all(AA[i][j]==4*I[i][j]+A[i][j]+A2[i][j] for i in range(N) for j in range(N)))
# P*(A+2I) == 0 ? (then range(P) = -2 eigenspace)
Ap2=[[A[i][j]+2*I[i][j] for j in range(N)] for i in range(N)]
X=mm(P3,Ap2); print("3P*(A+2I) == 0 :", all(X[i][j]==0 for i in range(N) for j in range(N)))
# J - 2D == (3/4)(P + A3)
D=[[Fr(0) if i==j else (Fr(3,4) if A[i][j] else Fr(3,8)) for j in range(N)] for i in range(N)]
ok=all(1-2*D[i][j] == Fr(3,4)*(Fr(P3[i][j],3)+A3[i][j]) for i in range(N) for j in range(N))
print("J - 2D == (3/4)(P + A_3):",ok)
# the metric d' of the proof in the paper: 3/4 on edges and on pairs at distance 3, 3/8 at distance 2
Dp=[[Fr(0) if i==j else (Fr(3,8) if dist[i][j]==2 else Fr(3,4)) for j in range(N)] for i in range(N)]
okp=all(1-2*Dp[i][j] == Fr(3,4)*Fr(P3[i][j],3) for i in range(N) for j in range(N))
print("J - 2D' == (3/4)P for the metric d' of the proof (so J - 2D' = 3E is PSD):",okp)
# odd girth of auxiliary graph (nodes: dist-2 pairs; edges: triangle equalities)
key=lambda a,b:(min(a,b),max(a,b))
E=[(i,j) for i in range(N) for j in range(i+1,N) if A[i][j]]
D2=[(i,j) for i in range(N) for j in range(i+1,N) if dist[i][j]==2]
aux={p:set() for p in D2}
for (y,y2) in E:
    for w in range(N):
        if dist[y][w]==2 and dist[y2][w]==2:
            aux[key(y,w)].add(key(y2,w)); aux[key(y2,w)].add(key(y,w))
best=None
for s in D2:
    d={s:0}; par={s:None}; q=deque([s])
    while q:
        u=q.popleft()
        for v in aux[u]:
            if v not in d: d[v]=d[u]+1; par[v]=u; q.append(v)
            elif d[v]==d[u]:  # odd cycle of length 2d+1
                L=2*d[u]+1
                if best is None or L<best[0]: best=(L,s,u,v)
print("odd girth of auxiliary graph:",best[0])
# (a shortest odd cycle consists of the five diagonals of a pentagon of P)
