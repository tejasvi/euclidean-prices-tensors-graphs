"""Minimal vectorized interval arithmetic with outward rounding (numpy float64).
Every result is widened outward by a relative 4e-15 plus absolute 1e-300 (basic ops are IEEE-correctly
rounded; transcendental functions get 1e-13 relative + 1e-15 absolute, far above libm error).
Intervals are tuples (lo, hi) of equal-shape float64 arrays."""
import numpy as np
EPS_B=4e-15; EPS_T=1e-13; ABS_T=1e-15
PI_UP=np.nextafter(np.pi,4.0)   # the double just above pi: upper end for angles and caps at pi
def _dn(x,e=EPS_B,a=1e-300): return x-np.abs(x)*e-a
def _up(x,e=EPS_B,a=1e-300): return x+np.abs(x)*e+a
def I(lo,hi=None):
    lo=np.asarray(lo,float); hi=lo if hi is None else np.asarray(hi,float)
    return (lo.copy(),hi.copy())
def add(a,b): return (_dn(a[0]+b[0]),_up(a[1]+b[1]))
def sub(a,b): return (_dn(a[0]-b[1]),_up(a[1]-b[0]))
def neg(a): return (-a[1],-a[0])
def mul(a,b):
    p=np.stack([a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]])
    return (_dn(p.min(0)),_up(p.max(0)))
def scal(c,a):  # c float scalar
    if c>=0: return (_dn(c*a[0]),_up(c*a[1]))
    return (_dn(c*a[1]),_up(c*a[0]))
def sq(a):
    lo=np.where((a[0]<=0)&(a[1]>=0),0.0,np.minimum(a[0]**2,a[1]**2))
    hi=np.maximum(a[0]**2,a[1]**2)
    return (np.maximum(_dn(lo),0.0),_up(hi))
def recip_pos(a):   # requires a.lo>0; entries with a.lo<=0 (or NaN) give NaN, which never certifies
    bad=~(a[0]>0)
    lo=np.where(bad,1.0,a[0]); hi=np.where(bad,1.0,a[1])
    r=(_dn(1.0/hi),_up(1.0/lo))
    return (np.where(bad,np.nan,r[0]),np.where(bad,np.nan,r[1]))
def div_pos(a,b): return mul(a,recip_pos(b))
def sqrt(a):
    return (np.maximum(_dn(np.sqrt(np.maximum(a[0],0.0))),0.0),_up(np.sqrt(np.maximum(a[1],0.0))))
def cos_0pi(a):   # argument assumed within [0,pi] (clipped); cos decreasing there
    lo=np.clip(a[0],0,np.pi); hi=np.clip(a[1],0,np.pi)
    return (np.maximum(_dn(np.cos(hi),EPS_T,ABS_T),-1.0),np.minimum(_up(np.cos(lo),EPS_T,ABS_T),1.0))
def sin_0pi(a):
    lo=np.clip(a[0],0,np.pi); hi=np.clip(a[1],0,np.pi)
    s1,s2=np.sin(lo),np.sin(hi)
    mn=np.minimum(s1,s2); mx=np.where((lo<=np.pi/2)&(hi>=np.pi/2),1.0,np.maximum(s1,s2))
    return (np.maximum(_dn(mn,EPS_T,ABS_T),0.0),np.minimum(_up(mx,EPS_T,ABS_T),1.0))
def arccos(a):    # decreasing on [-1,1]; argument clipped
    lo=np.clip(a[0],-1,1); hi=np.clip(a[1],-1,1)
    return (np.maximum(_dn(np.arccos(hi),EPS_T,ABS_T),0.0),np.minimum(_up(np.arccos(lo),EPS_T,ABS_T),PI_UP))
def iabs(a):
    lo=np.where((a[0]<=0)&(a[1]>=0),0.0,np.minimum(np.abs(a[0]),np.abs(a[1])))
    return (lo,np.maximum(np.abs(a[0]),np.abs(a[1])))
def imax(a,b): return (np.maximum(a[0],b[0]),np.maximum(a[1],b[1]))
def imin(a,b): return (np.minimum(a[0],b[0]),np.minimum(a[1],b[1]))
def clip(a,l,h): return (np.clip(a[0],l,h),np.clip(a[1],l,h))
def take(a,idx): return (a[0][idx],a[1][idx])
def width(a): return a[1]-a[0]
