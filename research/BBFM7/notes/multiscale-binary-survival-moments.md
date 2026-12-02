# Multiscale binary survival moments: a carry-DP-free moderate-saddle route

Status: **research candidate, not kernel checked**. Claim #454 (comment
7308739442). Pinned audited dependency: #410 at
`ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6`; signed reference scalar
ledger and 115-cell cover from #478 at
`087e74dd050ef3f9f7e23ef6df5245fff3d44b61`.
The latter's Lean build is not successful. No claim that its analytic
guards have been transported to the actual Fourier integral.

## Mathematical reduction

Use the already audited conditional multiscale source tail bound,
not independent lags. At stage i choose deterministic upper ratios
r_{i,j} >= rho(levelTilt j (levelTilt i z)), between 0 and 1. Then the
conditional excess E_i is dominated in increasing payoff order by
T_i(h) = product_j r_{i,j}^{floor(h/2^j)}. With m <= U, cap the comparison
excess G_i at floor(U/2^i); all surviving mass above the cap goes at
the cap, not discarded and renormalized. Iterated monotone conditional
expectations transport the actual dependent law to the independent
comparison innovations G_i. The actual lags satisfy
L_i <= (L_{i-1}+1)/2 + E_i and L_0 = E_0. For nonnegative upper
weights B_i, the first h lag contributions are therefore bounded
in increasing payoff order by

    Z = sum_i B_i(1-2^(-i)) + sum_j c_j G_j,
    c_j = sum_{i>=j} B_i 2^(j-i).

The mean and variance of Z use exact affine innovation moments.
This is not an independence assumption on the original distribution.

For T(h) = product_j r_j^{floor(h/2^j)}, the identity
T(2^k q+j) = T(2^k q) T(j) for 0 <= j < 2^k gives
t_k = T(2^k), S_k = sum_{j<2^k} T(j), H_k = sum_{j<2^k} j T(j),

    t_{k+1} = t_k^2 r_{k+1}, missing ratios = 1
    S_{k+1} = (1+t_k) S_k
    H_{k+1} = H_k + t_k(H_k+2^k S_k).

For incomplete prefix N=2^k+n, replace the second block by S(n),H(n).
For a cap K, mean = S(K+1)-1 and second raw moment =
2H(K+1)-S(K+1)+1. Above the last retained dyadic scale b, the full
blocks have ratio q=T(b)<1. Thus S_inf=S_b/(1-q) and
H_inf=H_b/(1-q)+b S_b q/(1-q)^2.
Variance is nondecreasing with the cap for a *fixed* survival law:
its increment is T(K+1)(2K+1-2 mu_K-T(K+1)) >= 0 because mu_K<=K.
These give uncapped comparison moments for arbitrary finite m.
There is no enumeration of parity/carry classes, and the finite sums
use logarithmically many dyadic block steps.

For the adverse positive part, write D=D_f+D_tail, where D_f has the
comparison above. Let s=4/(1-z). Monotone comparison and shifting at
min(E Z,s) give

    E[(D_f-s)_+^2] <= Var Z + (E Z-s)_+^2,
    E[(D_f-s)_+] <= (sqrt(Var Z+(E Z-s)^2)+E Z-s)/2.

For the second inequality use (x)_+=(|x|+x)/2 and Cauchy-Schwarz;
both bounds are increasing in the mean and variance. Since D>=0
and s>=0, (D(D-2s))_+ <= (D-s)_+^2. Apply Minkowski to
(D_f-s)_+ + D_tail (not to an unshifted absolute loss).
For the tail use the existing #410 marginal moment bounds and
the #478 weight and scalar-tail ledger; for m<=U additionally
B_i sqrt(U)/2^i bounds both normalized tail moments.

This replaces the carry-class moment DP by scalar recurrences.
The first three Lean modules are proof scripts, not verified
theorems: MultiBitLaw (source stochastic comparison), MultiBitBlocks
(dyadic sums and cap variance monotonicity), MultiBitReward
(affine moment recurrence and source positive-part square).
Remaining Lean obligations: compile and axiom audit these modules;
formalize geometric completion, affine first-positive-part bound,
prefix/suffix splitting and its literal meanLoss adapter; prove
the directed rational envelopes and replay, and transport #478's
analytic guard and integral to the unconditional moderate LC target.
The note does not claim those obligations are discharged.

## Exact-rational experiment

Use the original 115 consecutive z cells, with the same cutoff and
bad-tail parameter, and the same scalar Fourier guard as #478 except
for q and p (the adverse normalized square and first moment).
Three row domains are necessary with this envelope. A single
uncapped domain starting at 2048 fails in 53 cells.

| M | U | positive cells | minimum scalar lower margin |
|---:|---:|---:|---:|
| 2048 | none | 62/115 | -385248440411201891/5000000000000000000 |
| 2048 | 2560 | 115/115 | 8856719122482299159/20000000000000000000 |
| 2560 | 4096 | 115/115 | 5446941855935095547/10000000000000000000 |
| 4096 | none | 115/115 | 698335505503674047/1250000000000000000 |

Minimum over the 345 retained domain-cells is > 11/25. This is an
external exact-arithmetic result for the paper scalar ledger, not a
certified integral inequality. No arbitrary upper bound on m is used
for the last band. The code checks 260 exact finite comparison moment
enclosures. No floats participate in any inequality; displayed decimal
margins are only for readability.

## Reproduce

Run the Python code below with the standard library. This is the
executed local experiment, with the same compressed cell list also
checked against #478's published 115-cell table.

```python
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
Q=10**20; pad=F(1,10**12)
def dn(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def up(x):return -dn(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
@lru_cache(None)
def ex(x):
 assert x>=0
 p=up(1/(1+x/2**32))
 for _ in range(32):p=up(p*p)
 return p
@lru_cache(None)
def I(d,r):
 assert d>0
 v=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):v=up(v*(j-1)/(2*d))
 return v
@lru_cache(None)
def TG(d,b):
 assert d>0 and b>0
 c=2*d*b;return up(ex(d*b*b)*(b*b/c+2*b/c**2+2/c**3))
def volume(c,vu,M):
 assert c*M>=2
 return up(ex(c*M)*(F(22,7)*su(vu*M))**3/3)
@lru_cache(None)
def rows(lo,hi):
 rs=[]
 for i in range(9):
  w=2**i;x,y=lo**w,hi**w
  p,P=dn(x/(1+x)),up(y/(1+y));q,R=dn(x*x/(1+x*x)),up(y*y/(1+y*y))
  v,V=dn(p*(1-p)),up(P*(1-P));u,U=dn(q*(1-q)),up(R*(1-R))
  B=up(2*w*min(P-q,y*(1-x)/((1+x)*(1+x*x))))
  assert 0<=p<=P<=F(1,2) and 0<=q<=R<=F(1,2)
  rs.append((w,p,P,q,R,v,V,u,U,B,up(1-2*v),y/(1+y)))
 return tuple(rs)
def plus(a,b):return (dn(a[0]+b[0]),up(a[1]+b[1]))
def times(a,b):return (dn(a[0]*b[0]),up(a[1]*b[1]))
def scale(n,a):return (n*a[0],n*a[1])
def point(a):return (F(a),F(a))
@lru_cache(None)
def blockmom(r,K):
 assert r and all(0<=x<=1 for x in r)
 if K is None and r[0]>=1:return None
 t=[point(r[0])];S=[point(1)];H=[point(0)]
 depth=len(r)-1 if K is None else (K+1).bit_length()
 for k in range(depth):
  S.append(times(S[k],plus(point(1),t[k])))
  H.append(plus(H[k],times(t[k],plus(H[k],scale(2**k,S[k])))))
  t.append(times(times(t[k],t[k]),point(r[k+1] if k+1<len(r) else 1)))
 if K is None:
  q=t[depth];w=2**depth
  if q[1]>=1:return None
  inv=(dn(1/(1-q[0])),up(1/(1-q[1])))
  sh=times(S[depth],inv)
  hh=plus(times(H[depth],inv),times(scale(w,S[depth]),times(q,times(inv,inv))))
 else:
  def prefix(n):
   if n==0:return point(0),point(0)
   k=n.bit_length()-1
   if n==2**k:return S[k],H[k]
   ss,hh=prefix(n-2**k)
   return plus(S[k],times(t[k],ss)),plus(H[k],times(t[k],plus(hh,scale(2**k,ss))))
  sh,hh=prefix(K+1)
 ml=max(F(0),sh[0]-1);mh=sh[1]-1
 vh=up(2*hh[1]-ml-ml*ml)
 assert 0<=ml<=mh and vh>=0
 return ml,mh,vh

def moments(lo,hi,M,U):
 rs=rows(lo,hi);S=4/(1-lo);qmin=pmin=None;qp=pp=0
 for h in range(1,len(rs)+1):
  mu=sum(r[9]*(1-F(1,2**i)) for i,r in enumerate(rs[:h]));var=F(0)
  for i in range(h):
   w=rs[i][0];rr=tuple(r[10] for r in rs[i:]);mm=blockmom(rr,None if U is None else U//w)
   if mm is None:break
   c=sum(r[9]/2**j for j,r in enumerate(rs[i:h]))
   mu+=c*mm[1];var+=c*c*mm[2]
  else:
   tail=tailmean=F(1,10**9)
   for w,p,P,q,R,v,V,u,W,B,r,pu in rs[h:]:
    mul=2*w if p==0 else min(2*w,B/p)
    bb=up(mul*min(su(F(3,M)),su(F(3,2)*pu/w)))
    aa=up(mul*min(F(3,2)/sl(M),su(F(3,2)*pu/w)))
    if U is not None:
     cap=up(B*su(F(U))/w);bb=min(bb,cap);aa=min(aa,cap)
    tail+=bb;tailmean+=aa
   q=up((su(var+max(F(0),mu-S)**2)/sl(M)+tail)**2)
   p=up((su(var+(mu-S)**2)+mu-S)/(2*sl(M))+tailmean)
   if qmin is None or q<qmin:qmin,qp=q,h
   if pmin is None or p<pmin:pmin,pp=p,h
   continue
  break
 assert qmin is not None and pmin is not None
 return qmin,pmin,qp,pp

def cell(lo,hi,ai,b,M,U):
 a=F(ai,256);S=4/(1-hi)
 assert S*a<=F(3,2) and 0<a<=1-hi
 rs=rows(lo,hi)
 vl=dn(sum(2*w*v*(1-F(w,M)) for w,p,P,q,R,v,V,u,U0,B,r,pu in rs));vu=up(sum(2*w*V for w,p,P,q,R,v,V,u,U0,B,r,pu in rs)+pad)
 assert 0<vl<=vu
 Qref=E=J=pad
 for w,p,P,q,R,v,V,u,U0,B,r,pu in rs:
  D1=1-V*min(4,(w*a)**2);D2=1-U0*min(4,(2*w*a)**2);assert D1>0 and D2>0
  Qref+=up(w**3*V*V/D1)
  E+=up(w*w*max(0,2*U0-v)*(F(1,w) if p==0 else min(F(1,w),F(3,2)/(p*M)))/D2)
  J+=up(w*w*max(2*V*(1-2*p)/D1,8*U0*(1-2*q)/D2))
 def damp(t):return dn(sum(w*max(0,1-F(w,M))*min(2*v*(1-(t*w/2)**2/6)**2,4*u*(1-(t*w)**2/6)**2)/2 for w,p,P,q,R,v,V,u,U0,B,r,pu in rs if t*w<=2)/vu)
 d0=damp(a);gain=bad=F(0)
 for w,p,P,q,R,v,V,u,U0,B,r,pu in rs:
  if a*w>2 or p==0:continue
  A=2*v*(1-(a*w/2)**2/6)**2;B0=4*u*(1-(a*w)**2/6)**2;f=1-F(w,M)-F(w*b,M)/p
  if A>B0 and f>0:gain+=dn(w*f*(A-B0)/(2*vu));bad+=up(3*ex(F(b,2)))
 d=d0+gain
 assert d0>0
 q,p,qp,pp=moments(lo,hi,M,U)
 err=up(q/(2*vl)*I(d,4)+p*J/(6*sl(M)*vl**2)*I(d,6)+J*J/(72*M*vl**3)*I(d,8)+2*bad*I(d0,2))
 ref=up((S*S/(2*vl*M)+E/vl+F(1,12)/(vl*M))*I(F(1,2),4)+Qref/(vl*vl*M)*I(F(1,2),6)+TG(F(1,2),a*sl(vl*M)))
 t=a;tails=F(0)
 while t<1:
  y=min(2*t,F(1));tails+=TG(damp(y),t*sl(vl*M));t=y
 v0=rs[0][5];tails+=volume(2*(1-F(2,M))*v0*F(23,48)**2,vu,M)+volume(v0,vu,M)
 return dn(F(5,4)-err-ref-tails),qp,pp
# Consecutive cells compressed into constant (step, cutoff, b) runs.
RUNS=[(128,39,18),(128,37,16),(128,36,16),(128,34,16),(128,33,16),(128,31,14),(128,30,14),(128,29,14),(128,28,14),(128,27,14),(128,26,14),(128,25,14),(128,24,16),(128,23,16),(128,22,16),(128,21,14),(128,20,14),(128,19,14),(128,18,14),(128,18,14),(64,17,14),(64,16,14),(64,16,12),(64,16,12),(64,15,12),(64,15,12),(64,15,12),(64,14,12),(64,14,12),(64,13,14),(64,13,14),(64,13,12),(64,12,12),(64,12,12),(64,12,12),(32,11,12),(32,11,12),(16,11,12),(16,11,12),(16,11,12),(8,11,12),(8,10,12),(8,10,12),(8,10,12)] + [(8,10,14)]*17+[(8,9,14)]*11+[(8,9,16)]*2+[(4,9,16)]*10+[(4,8,16)]*5+[(4,8,10)]*13+[(8,8,10)]*7+[(4,8,10)]*6
CELLS=[];l=0
for step,a,b in RUNS:CELLS.append((l,l+step,a,b));l+=step
if __name__=='__main__':
 for r in [(F(1,2),F(2,3)),(F(3,4),F(5,6),F(7,8)),(F(9,10),F(99,100),F(1)),(F(1),F(1))]:
  for k in range(65):
   T=[prod(x**(h//2**j) for j,x in enumerate(r)) for h in range(1,k+1)]
   mu=sum(T,F(0));var=sum((2*h-1)*x for h,x in enumerate(T,1))-mu*mu
   ml,mh,vh=blockmom(r,k);assert ml<=mu<=mh and var<=vh
 print('260 exact finite moment enclosure tests passed',flush=True)
 print('cells',len(CELLS),CELLS[-1])
 assert len(CELLS)==115 and CELLS[0][0]==0 and CELLS[-1][1]==4096 and all(a[1]==b[0] for a,b in zip(CELLS,CELLS[1:]))
 for M,U in [(2048,None),(2048,2560),(2560,4096),(4096,None)]:
  out=[cell(F(1,3)+F(5*l,9*4096),F(1,3)+F(5*u,9*4096),a,b,M,U) for l,u,a,b in CELLS]
  m=min(v[0] for v in out);print(M,U,len(out),sum(x[0]>0 for x in out),m,float(m),max(x[1] for x in out),max(x[2] for x in out),flush=True)
```

## Environment and audit limitations

The local environment had neither Lean/Lake nor gh, and direct GitHub
DNS/network access from the container failed. The mandated local
check_research.py was not run. The GitHub connector was used for the
branch, claim and draft submission. The claim was entered after the
exploratory exact-rational experiment, before writing the modules.
No terminal declaration or protected file is changed. Do not merge
without successful kernel/axiom verification and the remaining
analytic transports.
