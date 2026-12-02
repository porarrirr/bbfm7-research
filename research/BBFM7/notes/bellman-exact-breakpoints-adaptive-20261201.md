# Exact saturation breakpoints and adaptive polar scalar replay (2026-12-01)

Refs #1, #228, #442, #480, #483, #462, #476, #479. Claim 7309494495.
Scope: partial mathematical and exact-arithmetic result; not a verified large-tilt source LC theorem.

## Count bound without a finite upper cutoff

Use the row envelope of #480 on a cell [l,Z], N=m*z, n=max(49,2048*l).
For w in 1,2,4,8,16,32, let f=32/31 for w=1 and f=1 otherwise.
Set s=w*f*(1+Z^w), v=2*s, c=2*Z^(w-1), b=2*w*Z^(2*w).
Write U_i(N)=min(s_i,c_i*N)+b_i, V_i(N)=min(v_i,c_i*N)+2*b_i and
C=sum b_i+10^-12. The head Bellman expression is

    F(N)=(1+C)^2+sum_i U_i(N)*max(0,V_i(N)+2*sum_{j>i}U_j(N)-2).

The #480 tail/source bounds are separate proof obligations. Conditional on
those bounds, its square budget is (32/31)*(F(N)+10^-9*N).

Partition [n,infinity) at all s_i/c_i and v_i/c_i >= n.
Between adjacent endpoints a,b, both U and V are affine nondecreasing;
U is nonnegative. Put N=(1-t)*a+t*b, 0<=t<=1.
For each term write u0=U_i(a), u1=U_i(b), h0=V_i(a)+2*sum_{j>i}U_j(a)-2,
h1 similarly, r0=max(0,h0), r1=max(0,h1).
Convexity of max(0,.) bounds its value at N by (1-t)*r0+t*r1.
The difference between the chord of the products and the product of chords is exactly

    (1-t)*u0*r0+t*u1*r1
      -((1-t)*u0+t*u1)*((1-t)*r0+t*r1)
      =t*(1-t)*(u1-u0)*(r1-r0) >= 0.

Consequently F lies below its chord on each such interval. There is no
need to insert zeroes of the positive parts as extra breakpoints.
If F(x)<=(D^2-10^-9)*x at the left endpoint n and each saturation endpoint,
then F(N)+10^-9*N<=D^2*N for every N>=n. Beyond the largest endpoint F
is constant, so the last comparison suffices for the entire halfline.
This replaces the 20-step geometric count mesh by exact saturation
points, and does not restrict m or N above.

## Integer-only comparisons

Round all four row entries upward to grid Q=10^6, using integer ceiling
division. Denote the scaled entries by s,v,c,b. Replace the scaled
correction by Q+sum b+1, which also bounds the old 10^-12 padding.
All these replacements increase the original score monotonically.
For an endpoint N=p/q (q>0), the integer U numerator is
min(s*q,c*p)+b*q, V numerator is min(v*q,c*p)+2*b*q.
The score times (Q*q)^2 is exactly

    ((Q+sum b+1)*q)^2
    + sum_i U_i * max(0,V_i+2*sum_{j>i}U_j-2*Q*q).

For D=W/1000 the required comparison after clearing denominators is

    integer_score <= 1000*(1000*W^2-1)*p*q.

Thus no rational normalization or transcendental computation occurs
in the count checker. Every candidate endpoint has positive denominator;
skip only p*288 < max(49*288,2048*L)*q.
The rounded rows' own saturation points are used, not the original
unrounded rows' saturation points.

## Ten-cell exact diagnostic

Use endpoints [0,4,9,19,41,56,66,75,83,90,96]/288, and
D numerators [284,393,396,344,408,406,381,367,360,358]/1000.
These closed cells cover [0,1/3], with z>0 in the source domain.
Retain the old #480 root weight, damping and high-arc constants, rather
than assume the sharper #483 or #479 results. The #480 scalar formulas
are evaluated with outward grid 10^6 and degree-six reciprocal Taylor
upper bound for exp(-x). The stronger count rounding above is checked
separately. All 82 eligible integer endpoint comparisons pass (counting
duplicates); all ten rational scalar margins exceed 1/5.

Exact margin numerators at denominator 10^6:
[450998,200654,220191,222141,206361,216863,208747,204145,210345,227404].
Minimum = 100327/500000. The number of tilt cells drops from 32 to 10.
This is a reduction in certificate size, not a measured Lean performance
claim. Neither the scalar margin nor the endpoint count proof implies
source LC without the source and analytic transport.

## Reproduction (Python 3 standard library; no floating-point acceptance)

```python
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
Q=10**6; pad=F(1,10**12); M=2048; a=F(1,4)
ws=[1,2,4,8,16,32]
ends=[0,4,9,19,41,56,66,75,83,90,96]
witnesses=[284,393,396,344,408,406,381,367,360,358]
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
def ceildiv(a,b):return (a+b-1)//b
def irows(Z):
 rows=[]
 for w in ws:
  f,g=(32,31) if w==1 else (1,1)
  s=Q*w*f*(288**w+Z**w);t=g*288**w
  rows.append((ceildiv(s,t),ceildiv(2*s,t),ceildiv(2*Q*Z**(w-1),288**(w-1)),ceildiv(2*Q*w*Z**(2*w),288**(2*w))))
 return rows
def intcount(L,Z,W):
 rows=irows(Z);n=max(49*288,2048*L)
 pts=[(n,288)]+[(p,c) for s,v,c,b in rows for p in [s,v]]
 H=1000*(1000*W*W-1);num=0
 for p,q in pts:
  assert q>0
  if p*288<n*q:continue
  U=[min(s*q,c*p)+b*q for s,v,c,b in rows]
  V=[min(v*q,c*p)+2*b*q for s,v,c,b in rows]
  B=((Q+sum(r[3] for r in rows)+1)*q)**2+sum(u*max(0,v+2*sum(U[i+1:])-2*Q*q) for i,(u,v) in enumerate(zip(U,V)))
  assert B<=H*p*q
  num+=1
 return num
@lru_cache(None)
def ex(x):
 assert x>=0
 return hi(1/sum(x**j/factorial(j) for j in range(7)))
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 s=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):s=hi(s*(j-1)/(2*d))
 return s
@lru_cache(None)
def TG(d,b):
 assert d>0 and b>0
 c=2*d*b
 return hi(ex(d*b*b)*(b*b/c+2*b/c**2+2/c**3))
def cell(L,R,W):
 l,Z=F(L,288),F(R,288);n=max(F(49),M*l);D=F(W,1000)
 rs=[]
 for w in ws:
  x,y=l**w,Z**w
  rs.append(dict(w=w,Vlo=lo(l**(w-1)/(1+y)**2),Vhi=hi(Z**(w-1)/(1+x)**2),Wlo=lo(l**(2*w-1)/(1+y*y)**2),Whi=hi(Z**(2*w-1)/(1+x*x)**2)))
 vl=lo(sum(2*r['w']*r['Vlo']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['Vhi'] for r in rs)+pad)
 J3=C4=pad
 for r in rs:
  w=r['w'];vu1=Z*r['Vhi'];vu2=Z*r['Whi']
  den1=1-vu1*min(4,(w*a)**2);den2=1-vu2*min(4,(2*w*a)**2)
  assert den1>0 and den2>0
  J3+=hi(w*w*max(2*r['Vhi']*(1-l**w)/(1+l**w)/den1,8*r['Whi']*(1-l**(2*w))/(1+l**(2*w))/den2))
  C4+=hi(w**3*2*r['Vhi']*vu1/(4*den1))
 S=hi(F(32,31))
 G=2*rs[0]['Vlo']*(1-a*a/12)
 for r in rs[1:3]:
  w=r['w'];G+=w*(1-F(w,M))*min(2*r['Vlo']*(1-(w*a)**2/12),4*r['Wlo']*(1-(2*w*a)**2/12))
 d=lo(G/(2*vu));dh=lo(F(9,10)*(rs[0]['Vlo']-2/n)/vu)
 assert 0<vl<=vu<=5 and d>0 and dh>0
 c2=hi(S*D*D/(2*vl));c4=hi(S*D*J3/(6*sl(n)*vl**2));c6=hi(S*J3*J3/(72*n*vl**3))
 err=hi(c2*I(d,4)+c4*I(d,6)+c6*I(d,8))
 s0=a*sl(vl*n)
 tail=TG(dh,s0)+F(1,1000)
 ref=TG(F(1,2),s0)+I(F(1,2),4)/(12*vl*n)+2*C4*I(F(1,2),6)/(vl*vl*n)
 return lo(F(5,4)-err-tail-ref)
triples=list(zip(ends,ends[1:],witnesses))
count=sum(intcount(*t) for t in triples)
vals=[cell(*t) for t in triples]
print(count,[int(v*Q) for v in vals],min(vals))
assert count==82 and min(vals)==F(100327,500000) and min(vals)>F(1,5)
```

## Verification and residual tasks

Local execution of the reproducer succeeded. The new Lean source contains
ordinary kernel-decision candidates for the integer and rational checks
and a candidate real endpoint theorem in the separate transport module.
They are not locally compiled: lean/lake/elan/gh unavailable and GitHub
DNS resolution failed in the execution container. The repository-required
local check_research.py, leanchecker, and axiom audit have not run. Connector
submission substitutes for local git/board CLI, not for verification.

The new real transport theorem bounds the scaled integer-cap score; still
needed: prove upward rounding and score domination for actual #480 row
caps, audit #471/#480 source weighted moments and tail, transport #462/#476
polar coefficients and #483 angular damping to the physical cell, prove
soundness of the scalar Gaussian and tail arithmetic and use #479's
source LC bridge (or the verified #410 joint integral bridge). Resolve the
coverage/Fourier coordinate seam in #438. No terminal source LC theorem
or acceptance-free full large-tilt proof is asserted. Keep issues open.
