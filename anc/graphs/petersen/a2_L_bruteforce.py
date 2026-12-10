# Exhaustive computation of L(L(P)) over all 3^15 maps; omega evaluated EXACTLY (Fractions) on the
# set of distinct achievable weight triples (w12,w13,w23).
import itertools, numpy as np
from fractions import Fraction as Fr
PE = [(i,(i+1)%5) for i in range(5)] + [(i,i+5) for i in range(5)] + [(5+i,5+(i+2)%5) for i in range(5)]
PE = [tuple(sorted(e)) for e in PE]
N=15
E=np.array([(i,j) for i in range(N) for j in range(i+1,N) if len(set(PE[i])&set(PE[j]))==1])
assert len(E)==30
def omega(x,y,z):
    a,b,c=sorted([x,y,z],reverse=True)
    if (a+b)*c>a*b: return Fr((x*y+y*z+z*x)**2,4*x*y*z)
    return Fr(a+b)
seen=set(); total=3**N; chunk=3**12
pw=3**np.arange(N,dtype=np.int64)
for start in range(0,total,chunk):
    idx=np.arange(start,min(total,start+chunk),dtype=np.int64)
    lab=(idx[:,None]//pw[None,:])%3
    a=lab[:,E[:,0]]; b=lab[:,E[:,1]]
    s=a+b; diff=(a!=b)
    w12=((s==1)&diff).sum(1); w13=((s==2)&diff).sum(1); w23=((s==3)&diff).sum(1)
    code=w12*961+w13*31+w23
    seen.update(np.unique(code).tolist())
triples=[(c//961,(c//31)%31,c%31) for c in seen]
vals=sorted(((omega(*t),t) for t in triples),reverse=True)
print("distinct weight triples:",len(triples))
print("top values:",[(str(v),t) for v,t in vals[:8]])
print("L(L(P)) =",vals[0][0],"=",float(vals[0][0]))
# max cut = max over maps with an empty class, i.e. over triples with at most one nonzero weight
mcut=max(sum(t) for t in triples if sorted(t)[0]==0 and sorted(t)[1]==0)
print("max over triples with only one nonzero weight (= maxcut):", mcut)
print("max total cut edges (3 classes):", max(sum(t) for t in triples))
print("is (12,8,8) (some permutation) achieved:", any(sorted(t)==[8,8,12] for t in triples))
