"""Alternative exact check by polarization. Run with ordinary Python 3."""
from itertools import combinations, permutations, product
from fractions import Fraction as Q
from pathlib import Path
import gzip,json
base=Path(__file__).resolve().parent
data=json.loads((base/'graphs.json').read_text())
expected=[240,275,358,446,471,473,487,521,620,729,732,734,751,752,756,757,761,771,777,780,781,793,804,813]
def check(b):
 if not b:raise ArithmeticError('replay failed')
check(sorted(map(int,data))==expected)
U=range(7); pairs=list(combinations(U,2))
def witness(E):
 # Score by maximizing over the three choices of the smallest weight
 # after checking strict triangle inequalities on reciprocal weights.
 def value(t):
  a=b=c=0
  for i,j in E:
   if t[i]==t[j]:continue
   k=t[i]+t[j]
   if k==1:a+=1
   if k==2:b+=1
   if k==3:c+=1
  M=a*b+b*c+a*c
  if 2*max(a*b,b*c,a*c)<M:r=Q(M*M,4*a*b*c)
  else:r=Q(max(a+b,b+c,a+c))
  return r,(a,b,c),t
 L,(a,b,c),t=max(value(t) for t in product(range(3),repeat=7))
 if L==9:
  t=next(t for t in product(range(2),repeat=7) if sum(t[i]!=t[j] for i,j in E)==9)
  a,b,c=9,0,0
 else:
  M=a*b+b*c+a*c
  p=[Q(x,M) for x in [a*b,a*c,b*c]]
  check(sum(p)==1 and min(p)>0 and max(p)<Q(1,2))
  D=[[Q(0)]*3 for _ in range(3)]
  for i,j in combinations(range(3),2):
   D[i][j]=D[j][i]=(1-2*p[3-i-j])/(4*p[i]*p[j])
  for i,j,k in permutations(range(3)):
   check(D[i][j]+D[i][k]>D[j][k])
   check(sum(p[l]*D[i][l] for l in range(3))==Q(1,2))
  check(sum(D[t[i]][t[j]] for i,j in E)==L)
 return L,(a,b,c),''.join(map(str,t))
def replay(g):
 R=data[str(g)]
 code=R['g6'];check(len(code)==5 and code[0]=='F')
 E=set()
 for k,(j,i) in enumerate(( (j,i) for j in U for i in range(j) )):
  if (ord(code[1+k//6])-63) & (32>>(k%6)):E.add((i,j))
 check(E==set(map(tuple,R['E'])))
 L,w,t=witness(E);check(L==Q(R['L']))
 with gzip.open(base/'proofs'/f'{g}.json.gz') as f:anchors,tree,leaves=json.load(f)
 # Stabilizer of the ordered list of previously selected unordered pairs.
 rules=[]
 for j,e in enumerate(anchors):
  orbit=set()
  for p in permutations(U):
   if any({p[i],p[k]}!={i,k} for i,k in anchors[:j]):continue
   if {tuple(sorted((p[i],p[k]))) for i,k in E}!=E:continue
   orbit.add(tuple(sorted((p[e[0]],p[e[1]]))))
  rules.extend((f,tuple(e)) for f in sorted(orbit) if f!=tuple(e))
 frontier={''}
 for p in sorted(tree,key=len):
  frontier.remove(p);frontier.update([p+'0',p+'1'])
 check(frontier==set(leaves))
 allrows=0;pc=0
 for p,(den,rows) in leaves.items():
  allrows+=len(rows)
  check(type(den)==int and den>0)
  weights=set()
  for n,*ts in rows:
   check(type(n)==int and n>0 and len(ts) in (1,2))
   if len(ts)==1:pc+=1;check(0<=ts[0]<105)
   for a in ts:
    if type(a)==list:
     check(len(a)==7 and all(type(i)==int and i>=0 for i in a));weights.add(tuple(a))
    else:check(type(a)==int and a>=0)
  rows=[(n,tuple(tuple(a) if isinstance(a,list) else a for a in ts)) for n,*ts in rows]
  for i,j in __import__('itertools').combinations_with_replacement(range(22),2):
   # e_i or e_i + e_j
   x=[0]*22;x[i]=x[j]=1;z=x[21]
   D=[[0]*7 for _ in U]
   for k,(a,b) in enumerate(pairs):D[a][b]=D[b][a]=x[k]
   S=L.denominator*sum(D[a][b] for a,b in E)-L.numerator*z
   terms=[z,S]
   terms.extend(D[o][a]+D[o][b]-D[a][b] for o in U for a,b in pairs if o not in (a,b))
   terms.extend(x[:21]);terms.extend(z-y for y in x[:21])
   terms.extend(D[a][b]-D[c][d] for (a,b),(c,d) in rules)
   for k,bit in enumerate(p):
    idx,m=tree[p[:k]];check(0<=idx<21)
    terms.append((2*int(bit)-1)*(64*x[idx]-m*z))
   tab=dict(enumerate(terms))
   for a in weights:
    tab[a]=sum(a)**2*z-4*sum(a[r]*a[s] for r,s in {pairs[k] for k in (i,j) if k<21})
   pt=[]
   for a,b,c,d in combinations(U,4):
    q=(D[a][b]*D[c][d],D[a][c]*D[b][d],D[a][d]*D[b][c])
    pt.extend(sum(q)-2*e for e in q)
   check(den*z*S+sum(n*(pt[y[0]] if len(y)==1 else tab[y[0]]*tab[y[1]]) for n,y in rows)==0)
 print(g,code,L,t,','.join(map(str,w)),len(leaves),allrows,pc,flush=True)
 return len(leaves),allrows,pc
print('id graph6 L colors weights leaves terms Ptolemy')
stats=[replay(g) for g in expected]
print('PASS',len(stats),'graphs; totals',*map(sum,zip(*stats)))
print('Excluding 240:',*map(sum,zip(*stats[1:])))
