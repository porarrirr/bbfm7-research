# Parity-conditioned two-stride angular-loss MGF

Task #446, root #1. Based on CI-verified #410 (ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6). The backward contraction is adapted from #488, but the local MGF uses the literal two-stride source inequality rather than a single geometric envelope.

## Mathematical derivation

For the actual zero-padded conditional excess weights w(e), the already established multiscale pointwise bound gives w(e+1) <= r w(e) and w(e+2) <= s w(e), where r = rho(z) and s = r^2 rho(z^2). Set W(j)=w(2j)+w(2j+1). For u>=1,
```
w(2j)+u*w(2j+1) <= (1+r*u)/(1+r) * W(j)
W(j+1) <= s*W(j).
```
The first follows by multiplying (u-1) and (r*w(2j)-w(2j+1)); the second adds the two stride-two inequalities. Summing and applying the finite geometric payment with ratio s to W gives, if s*u^2<1,
```
E[u^E] <= (1+r*u)/(1+r) * (1-s)/(1-s*u^2).
```
This is for the original conditional law, without any independent geometric replacement. For x=t*T <= y=a2*T and 2*y<1-s, bound exp(x) by 1/(1-x), exp(2*x) by 1/(1-2*x), and use 1+h<=exp(h). Thus
```
B(z,a2,T) = T*(r/((1+r)*(1-a2*T)) + 2*s/(1-s-2*a2*T))
conditional E[exp(t*T*L)] <= exp(t*T*(m-a)+t*B(z,a2,T)).
```
Contract backwards with T_i=c_i+T_(i+1)/2 and sum K=Sum_i(B(z_i,a2,T_i)+T_(i+1)/2), exploiting the actual carry inequality 2*(m/2-(m-l)/2)<=l+1. At the root E[exp(t*H)]<=exp(t*K). The clipped adverse payment is at most
```
exp(-R*t)*E[P] + 2*K*t*exp(-(R-K)*t).
```
The final bound requires the explicitly stated deterministic path damping and guard; it does not require an unproved stochastic lag-independence or exceptional-path bound. No complete signed curvature theorem is claimed.

## Exact rational diagnostic

Reproduce the original #488 115 continuous z-cells, row floor 2048, mask optimization, directed rational rounding, and replace its local K formula with B. The following standalone Python uses fractions for all comparisons. The printed floating values are only for readability; this is not a Lean certificate. The original #478 reference polar margin is **not independently replayed** here.

```python
from fractions import Fraction as F
from math import isqrt
M=2048;Q=10**20;pad=F(1,10**12)
def dn(x): x=F(x);return F(x.numerator*Q//x.denominator,Q)
def up(x):return -dn(-x)
def sl(x):x=F(x);return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
def I(d,r):
 assert d>0
 v=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):v=up(v*(j-1)/(2*d))
 return v
def ex(x):
 p=up(1/(1+x/2**32))
 for _ in range(32):p=up(p*p)
 return p
CELLS=[]
def add(width, pairs):
 for ai,b in pairs:
  l=CELLS[-1][1] if CELLS else 0
  CELLS.append((l,l+width,ai,b))
add(128,[(39,18),(37,16),(36,16),(34,16),(33,16),(31,14),(30,14),(29,14),(28,14),(27,14),(26,14),(25,14),(24,16),(23,16),(22,16),(21,14),(20,14),(19,14),(18,14),(18,14)])
add(64,[(17,14),(16,14),(16,12),(16,12),(15,12),(15,12),(15,12),(14,12),(14,12),(13,14),(13,14),(13,12),(12,12),(12,12),(12,12)])
add(32,[(11,12),(11,12)])
add(16,[(11,12),(11,12),(11,12)])
add(8,[(11,12),(10,12),(10,12),(10,12)]+[(10,14)]*17+[(9,14)]*11+[(9,16)]*2)
assert CELLS[-1][1]==3904
add(4,[(9,16)]*10+[(8,16)]*6+[(8,10)]*12)
assert CELLS[-1][1]==4016
add(8,[(8,10)]*7)
add(4,[(8,10)]*6)
assert len(CELLS)==115 and CELLS[-1][1]==4096
def compute(cell):
 l,u,ai,b=cell;lo=F(1,3)+F(5*l,9*4096);hi=F(1,3)+F(5*u,9*4096);a=F(ai,256)
 rows=[]
 for i in range(9):
  w=2**i;x,y=lo**w,hi**w
  p,P=dn(x/(1+x)),up(y/(1+y));q,R=dn(x*x/(1+x*x)),up(y*y/(1+y*y))
  v,V=dn(p*(1-p)),up(P*(1-P));uu,U=dn(q*(1-q)),up(R*(1-R))
  rows.append((w,p,v,V,uu,up(1-2*v),up(1-2*uu)))
 vl=dn(sum(2*w*v*(1-F(w,M)) for w,p,v,V,uu,r,rchild in rows));vu=up(sum(2*w*V for w,p,v,V,uu,r,rchild in rows)+pad)
 d0=F(0);gain=bad=F(0);gains=[];coef=[];rs=[]
 for w,p,v,V,uu,r,rchild in rows:
  if a*w>2:break
  A=2*v*(1-(a*w/2)**2/6)**2;B=4*uu*(1-(a*w)**2/6)**2
  d0+=w*(1-F(w,M))*min(A,B)/(2*vu)
  f=1-F(w,M)-F(w*b,M)/p
  if A>B and f>0:
   gain+=dn(w*f*(A-B)/(2*vu));bad+=up(3*ex(F(b,2)))
  gains.append(w*(1-F(w,M))*max(F(0),A-B)/(2*vu))
  coef.append(w*w*max(F(0),A-B)/2);rs.append((r,r*r*rchild))
 d0=dn(d0);old_d=d0+gain;old_pay=2*bad*I(d0,2)
 opts=[[],[]]
 for mask in range(1<<len(coef)):
  for mode in (0,1):
   t=F(0);K=F(0);g=F(0)
   for i in reversed(range(len(coef))):
    K+=t/2;t=t/2+(coef[i] if mask>>i&1 else 0)
    r,s=rs[i];x=t*a*a
    if mode==0:
     if x>=1-r:break
     K+=r*t/(1-r-x)
    else:
     if 2*x>=1-s:break
     K+=t*(r/((1+r)*(1-x))+2*s/(1-s-2*x))
    if mask>>i&1:g+=gains[i]
   else:
    dr=dn(d0+g);kap=up(K/(vl*M));dd=dr-kap
    if dd>0 and dr>=old_d:opts[mode].append((dr,2*kap*I(dd,4),mask,kap))
 return old_d,old_pay,*(min(lst,key=lambda y:y[1]) for lst in opts)
res=[compute(c) for c in CELLS]
old=max(x[2][1]-x[1] for x in res);new=max(x[3][1]-x[1] for x in res)
assert all(x[3][1]<=x[2][1] for x in res)
assert sum(x[2][1]<=x[1] for x in res)==86
assert sum(x[3][1]<=x[1] for x in res)==101
assert new<F(94,10000)
assert min(x[3][0]-x[3][3] for x in res)>F(34,100)
assert F(126315,10000000)-new>F(3,1000)
print(len(res),float(old),float(new))
```

Executed locally: all assertions passed. Max old MGF increase over #478 exceptional-path payment = 0.01101115584462225; parity = 0.009313737932587125. New payment no larger than old MGF on 115/115 cells, no larger than exceptional-path payment on 101/115 (previously 86). Minimum new effective rate = 0.34952071878148466. Conditional on the reported #478 full scalar margin exceeding 0.0126315, the subtraction leaves >0.003; the premise is not kernel-established by this note.

## Status / exact next step

Lean candidates: BBFM7ParityExcessMGF.lean (actual_parity_mgf and conditional_exp_cap), BBFM7ParityAngularLoss.lean (joint_exp_cap, actual_exp_cap, actual_clipped_payment). No sorry, admitted axioms or unsafe primitives introduced. Local Lean, Lake, gh unavailable; direct clone blocked by DNS. Mandatory local check could not run. Draft only; obtain Research CI at this exact head. Recheck all Lean proofs and axiom output. Integrate the guard and directed cell certificate in Lean, connect to signed moderate curvature and exterior arc, then combine with remaining regimes. Neither #446 nor #1 is closed by this work.
