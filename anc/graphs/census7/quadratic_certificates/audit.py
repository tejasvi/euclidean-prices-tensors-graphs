"""Standard library only. Check identities as integer polynomials in d_ij and z."""
import json,gzip,itertools as it,sys
from pathlib import Path
from fractions import Fraction
from collections import defaultdict
root=Path(__file__).resolve().parent
V=range(7);P=list(it.combinations(V,2))
def require(test):
 if not test:raise ValueError("invalid certificate")
def index(i,j):return P.index(tuple(sorted((i,j))))
def evaluate(E,t):
 a,b,c=sorted((sum({t[i],t[j]}=={x,y} for i,j in E) for x,y in it.combinations(range(3),2)),reverse=True)
 return Fraction((a*b+a*c+b*c)**2,4*a*b*c) if (a+b)*c>a*b else Fraction(a+b)
def graph(g):
 rec=json.loads((root/'graphs.json').read_text())[str(g)]
 require(rec['gid']=='7.'+str(g) and rec['g6'][0]=='F')
 b=''.join(format(ord(c)-63,'06b') for c in rec['g6'][1:])
 E=[(i,j) for i,j in P if b[j*(j-1)//2+i]=='1']
 require(E==list(map(tuple,rec['E'])))
 L=max(evaluate(E,t) for t in it.product(range(3),repeat=7))
 require(L==Fraction(rec['L']))
 return E,L
def forms(E,L,anchors):
 S={index(*e):L.denominator for e in E};S[21]=-L.numerator
 F=[{21:1},S]
 for a in V:
  for b,c in it.combinations([i for i in V if i!=a],2):
   F.append({index(a,b):1,index(a,c):1,index(b,c):-1})
 F.extend({i:1} for i in range(21))
 F.extend({21:1,i:-1} for i in range(21))
 def act(p,e):return tuple(sorted(p[i] for i in e))
 H=[p for p in it.permutations(V) if all(act(p,e) in E for e in E)]
 for e in anchors:
  e=tuple(e);require(e in P)
  for f in sorted({act(p,e) for p in H}-{e}):F.append({index(*f):1,index(*e):-1})
  H=[p for p in H if act(p,e)==e]
 return F
def lin(t,F):
 if type(t)==int:
  require(0<=t<len(F));return F[t]
 require(len(t)==7 and all(type(a)==int and a>=0 for a in t))
 return {21:sum(t)**2,**{k:-4*t[i]*t[j] for k,(i,j) in enumerate(P) if t[i]*t[j]}}
def poly(t,F):
 out=defaultdict(int)
 if len(t)==1:
  r=t[0];require(type(r)==int and 0<=r<105)
  a,b,c,d=list(it.combinations(V,4))[r//3]
  for k,(x,y,z) in enumerate([(b,c,d),(c,b,d),(d,b,c)]):
   out[tuple(sorted((index(a,x),index(y,z))))]+= -1 if k==r%3 else 1
 else:
  a,b=t
  for i,x in lin(a,F).items():
   for j,y in lin(b,F).items():out[min(i,j),max(i,j)]+=x*y
 return out
def branch(k,m,b):
 require(type(k)==int and 0<=k<21 and type(m)==int)
 sign=1 if b=='1' else -1
 return {k:64*sign,21:-m*sign}
def audit(g):
 E,L=graph(g)
 with gzip.open(root/'proofs'/f'{g}.json.gz','rt') as f:anchors,splits,leaves=json.load(f)
 A=forms(E,L,anchors);seen=set();used=set()
 def visit(p,F):
  if p in splits:
   seen.add(p)
   for b in '01':visit(p+b,F+[branch(*splits[p],b)])
  else:
   den,rows=leaves[p];used.add(p)
   require(type(den)==int and den>0)
   total=defaultdict(int)
   for w,*t in [[den,0,1]]+rows:
    require(type(w)==int and w>0)
    for key,c in poly(t,F).items():total[key]+=w*c
   require(all(x==0 for x in total.values()))
 visit('',A);require(seen==set(splits) and used==set(leaves))
 print('PASS',g,str(L),len(used),sum(len(r) for _,r in leaves.values()),flush=True)
if __name__=='__main__':
 for g in (list(map(int,sys.argv[1:])) or sorted(map(int,json.loads((root/'graphs.json').read_text())))):audit(g)
