# Compact real scalar guards for the literal large-tilt polar integral

Refs #1, #228, #442, #462, #476, #479, #480, #483. Claim
7309495989. Main inspected at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
The original claim branch was created at #480's head, but its dependencies
failed Research; this standalone branch targets main so the scalar arithmetic
can be checked independently without inheriting those failures. The parallel
breakpoint derivation is credited to the note at c9002c46ffe516b90c75c7d46f132b7e0527d402.

## Mathematical change

The #480 head Bellman score is piecewise convex on each interval between
saturation breakpoints, as independently derived by the parallel claim.
For a physical cell [l,Z] and N=m*z>=n=max(49,2048*l), use
s=w*f*(1+Z^w), t=2*s, c=2*Z^(w-1), b=2*w*Z^(2*w),
where f=32/31 at w=1 and 1 otherwise. Round each of s,t,c,b UP to the
grid 10^-6 BEFORE evaluating the head score. All four coefficients
only enter monotonically, so rounding cannot decrease the upper bound.

For the rounded rows put U_i=min(s_i,N*c_i)+b_i,
V_i=min(t_i,N*c_i)+2*b_i, C=sum b_i+10^-12 and
F(N)=(1+C)^2+sum U_i max(0,V_i+2 sum_{j>i} U_j-2).
The maximum of F(N)/N for all real N>=n occurs at n or one of the
saturation breakpoints s_i/c_i,t_i/c_i above n. On a consecutive
interval the U,V are affine nondecreasing; the positive part H is
convex nondecreasing, and the chord of U*H exceeds the product of
the chords by a(1-a)(U(R)-U(L))(H(R)-H(L))>=0. On the saturated
half-line F is constant. This is a proof over the unbounded continuum,
not a sample check. Retain six strides, use #480's analytic tail
10^-9*N and correction 10^-12. The resulting H bound is
max F(x)/x+10^-9, and each rational D is checked against H<=D^2.

An exact independent calculation used eight continuous tilt cells
with endpoints [0,6,15,31,40,47,53,59,64]/192, grid 10^-6,
the sixth-order reciprocal Taylor bound, pi<22/7 and #479's sharper
tail/rate. All eight margins exceed 1/10; minimum 20119/200000.
However, to simplify formal verification further, the new module uses
a different ten-cell partition and only the elementary inequalities
pi<4 and exp(-x)<=(1+x/32)^(-32) for x>=0. The latter follows by
raising 1+x/32<=exp(x/32) to the 32nd power and inverting.
No Taylor-sum lemma, 32 nested directed exponential squarings,
exact irrational evaluation, or giant recursive acceptance Boolean is needed.

Cell endpoints (denominator 192):
0,6,13,27,36,42,48,53,57,61,64.
For each cell the explicit sqrt, exponential, moment, tail and final
margin witnesses are in the new Lean data table. They are not acceptance
literals: Cert contains the exact elementary rational inequalities;
cert_all attempts to prove them with ordinary norm_num on all ten
closed cells. The real proof uses monotonicity of exp and reciprocal,
pi<4, and the exact closed Gaussian moment recurrence. In particular
cell_margin supplies the actual #479 closedTail/lowBudget guard plus
1/10 for EVERY real V>=v0, and cell_cutoff supplies s0<=sqrt(V)/4.
covers proves the physical tilt coverage by elementary inequalities.
These three definitions closedEven, closedTail, lowBudget are
intentionally textually the same real formulas as #479.

## Source transport still required

Write N=m*z and V=refVariance at exhausting depth, and J,Q for the
#462 actual cubic and reference quartic budgets. Use the #476 six-row
deterministic envelopes vl*N<=V<=vu*N, J<=J3*N, Q<=2*C4*N, and
#483's reserve R>=G*N*theta^2/2. The #480 actual root-weighted moments
are E W<=S=32/31, E W*(meanLoss-1)^2<=S*D^2*N,
E W*max(0,meanLoss-1)<=S*D*sqrt(N). These remain candidate
source results pending their own Lean verification. The literal signed
polar lower comparison becomes exactly the #479 lowComparison with
q>=2*C4/(vl^2*n), c2>=S*D^2/(2*vl),
c4>=S*D*J3/(6*sqrt(n)*vl^2), c6>=S*J3^2/(72*n*vl^3),
d<=G/(2*vu) and dh<=.9*(root-1/n)/vu.
The literal shift k=OuterEndpoints.mean m z-1 equals refMean-1 at
depth Nat.log 2 m+1. The table uses v0<=vl*n and all the stated
directions, so the compact guard needs no separate real scalar-margin
hypothesis after these physical-cell transports have actually passed.
The old source API hardwires j/96, so the physical cell transport must
be generalized to the ten cells before this module can discharge LC;
do not claim that its guard alone proves the original numerator LC.

## Exact reproduction (Python standard library)

All acceptance comparisons below are exact Fraction operations; the
witnesses in the Lean table are decimal integers at scale 10^6 except
the cell endpoints and D (denominator 1000).

~~~python
from fractions import Fraction as F
from math import isqrt
Q=10**6; pad=F(1,10**12); a=F(1,4); ws=[1,2,4,8,16,32]
def lo(x):
 x=F(x); return F(x.numerator*Q//x.denominator,Q)
def hi(x): return -lo(-x)
def sl(x): return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x): return sl(x)+F(1,Q)
def square_budget(Z,n):
 ts=[]
 for w in ws:
  f=F(32,31) if w==1 else F(1)
  s=w*f*(1+Z**w)
  ts.append(tuple(hi(t) for t in (s,2*s,2*Z**(w-1),2*w*Z**(2*w))))
 C=sum(t[3] for t in ts)+pad
 def num(N):
  U=[min(s,N*c)+p for s,v,c,p in ts]
  V=[min(v,N*c)+2*p for s,v,c,p in ts]
  return (1+C)**2+sum(u*max(0,v+2*sum(U[i+1:])-2)
    for i,(u,v) in enumerate(zip(U,V)))
 pts={n}|{x/c for s,v,c,p in ts for x in (s,v) if x/c>=n}
 return max(num(x)/x for x in pts)+F(1,10**9)
def cell(i,j):
 l,Z=F(i,192),F(j,192); n=max(F(49),2048*l)
 H=square_budget(Z,n)
 D=F(isqrt(H.numerator*10**6//H.denominator)+1,1000)
 assert H<=D*D
 rs=[]
 for w in ws:
  x,y=l**w,Z**w
  rs.append((w,lo(l**(w-1)/(1+y)**2),hi(Z**(w-1)/(1+x)**2),
     lo(l**(2*w-1)/(1+y*y)**2),hi(Z**(2*w-1)/(1+x*x)**2)))
 vl=lo(sum(2*w*L*(1-F(w,2048)) for w,L,U,LL,UU in rs))
 vu=hi(sum(2*w*U for w,L,U,LL,UU in rs)+pad)
 J3=C4=pad
 for w,L,U,LL,UU in rs:
  a1=1-Z*U*min(4,(w*a)**2); a2=1-Z*UU*min(4,(2*w*a)**2)
  assert a1>0 and a2>0
  J3+=hi(w*w*max(2*U*(1-l**w)/(1+l**w)/a1,
                 8*UU*(1-l**(2*w))/(1+l**(2*w))/a2))
  C4+=hi(w**3*2*U*(Z*U)/(4*a1))
 G=2*rs[0][1]*(1-a*a/12)
 for w,L,U,LL,UU in rs[1:3]:
  G+=w*(1-F(w,2048))*min(2*L*(1-(w*a)**2/12),
                         4*LL*(1-(2*w*a)**2/12))
 d=lo(G/(2*vu)); dh=lo(F(9,10)*(rs[0][1]-1/n)/vu)
 S=F(32,31)
 c2=hi(S*D*D/(2*vl)); c4=hi(S*D*J3/(6*sl(n)*vl**2))
 c6=hi(S*J3**2/(72*n*vl**3))
 V0=lo(vl*n); s0=lo(sl(V0)/4); q=hi(2*C4/(vl**2*n))
 def tail(x):
  y=x*s0*s0; x0=F(y.numerator*100//y.denominator,100)
  e=hi((1+x0/32)**(-32))
  T=hi(e*(s0/(2*x)+1/(4*x*x*s0)))
  assert x0<=x*s0*s0 and e*(1+x0/32)**32>=1
  return x0,e,T
 x0,e0,T0=tail(F(1,2)); xh,eh,Th=tail(dh)
 b0=su(F(2)); bd=su(1/d)
 I04=hi(3*b0); I06=hi(15*b0)
 Id4=hi(bd*3/(4*d*d)); Id6=hi(bd*15/(8*d**3)); Id8=hi(bd*105/(16*d**4))
 margin=F(5,4)-T0-I04/(12*V0)-q*I06-c2*Id4-c4*Id6-c6*Id8-Th-F(1,50000)
 assert 0<vl<=vu<=5 and 0<d and 0<dh and 0<s0 and 16*s0*s0<=V0
 assert b0*b0>=2 and bd*bd*d>=1 and margin>F(1,10)
 values=[V0,q,c2,c4,c6,d,dh,s0,b0,bd,x0,e0,T0,xh,eh,Th,I04,I06,Id4,Id6,Id8]
 assert all(v*Q==int(v*Q) for v in values)
 print([i,j,int(D*1000)]+[int(v*Q) for v in values])
 return margin
ends=[0,6,13,27,36,42,48,53,57,61,64]
v=[cell(i,j) for i,j in zip(ends,ends[1:])]
print(min(v))
assert min(v)==F(761525462267138621,7479479000000000000)
~~~

Executed exact diagnostic: 10/10 margins exceed 1/10, minimum
761525462267138621/7479479000000000000 (approximately 0.10181530856).
The compact real certificate is less reliant on delicate transcendental
arithmetic than the earlier #480 grid 10^16 replay. No upper count cap.

## Verification boundary

Local Lean/Lake/elan/gh absent; direct Git DNS resolution failed.
The exact-head runs #479 46624503893, #480 46624859599, #483 46625295045
failed during build/audit. #438 fetch returned 404. No claim of local
check_research.py, kernel verification, or axiom audit for this new module.
Require exact-head Research CI; repair any reported elaboration errors.
This draft has an independent scalar proof candidate, not the completed
literal source theorem. The issue stays open; do not close #228/#442/#1.
