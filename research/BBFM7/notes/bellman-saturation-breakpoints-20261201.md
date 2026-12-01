# Exact saturation-breakpoint maximum for the unbounded signed Bellman budget

Refs #1, #228, #442, #462, #471, #476, #479, #480, #483.
Claim 7309508319. Main pinned at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This is a mathematical derivation and an executed exact external diagnostic,
not a kernel-verified source log-concavity theorem. No Lean source or protected
file is changed. The separate active analytic-budget claim is #issuecomment-7309495989.

## Exact all-count maximum (no count mesh or sampled cutoff)

Use the literal-law signed Bellman unrolling and row envelopes of #480
(head 7934cf3f6f6001b815e8219e175878c690860d9b). For a continuous tilt
cell [l,Z], 0 < z <= 1/3, m >= 2048, N=m*z >= n=max(49,2048*l),
each capped row has constants s_i,t_i,c_i,b_i >= 0, c_i>0 (Z>0), and
U_i(N)=min(s_i,c_i*N)+b_i, V_i(N)=min(t_i,c_i*N)+2*b_i.
Let C bound the total parity payment. The exact deterministic head numerator is

    F(N)=(1+C)^2+sum_i U_i(N)*max(0,V_i(N)+2*sum_(j>i) U_j(N)-2).

Let B be the sorted distinct set consisting of n and all s_i/c_i,
t_i/c_i at least n. Then

    sup_(N>=n) F(N)/N = max_(x in B) F(x)/x.

Proof: On any consecutive interval [L,R] of B, all capped rows
are affine and nondecreasing (including the endpoints). Write
N=(1-a)L+aR, 0<=a<=1, and let
H_i=max(0,V_i+2*sum_(j>i) U_j-2).
H_i is convex and nondecreasing on [L,R], being the maximum of
zero and an affine nondecreasing function. Thus
H_i(N)<=(1-a)H_i(L)+aH_i(R). Since U_i(N)>=0, multiplying by
the affine U_i(N) preserves the bound. The difference between
the chord of U_i*H_i and the product of the two chords is exactly

    a*(1-a)*(U_i(R)-U_i(L))*(H_i(R)-H_i(L)) >= 0.

Consequently F(N)<=(1-a)F(L)+a F(R). Put
M=max(F(L)/L,F(R)/R). Since L,R>0 this chord is <=M*N.
After the last breakpoint every row is saturated, so F is
constant and F(N)/N is nonincreasing. The finite maximum is
attained in the domain, proving equality. No breakpoints from
the adverse positive part need be enumerated. This is not the
older clipped norm breakpoint argument: it applies to the exact
signed Bellman score used by #480's qNum/realNum.

## Reduce head to five strides

The #480 proof gives, for w=2^i>=64, P=3^(-w/2), T=sqrt(N)>=7,
u_i<=3*w*P*T, v_i<=5*w*P*T, b_i<=2*w*P. Its elementary
proof (12*w<=4*w^2 and 24*w<=9*w^2) applies unchanged for w>=32.
The geometric contraction of w*3^(-w/2) at doubling is at most 1/2.
For all finite depths the omitted w>=32 therefore obey

    sum_tail u <= 6*32*3^(-16)*T < 10^(-5)*T
    sum_tail v <= 10*32*3^(-16)*T < 10^(-5)*T
    sum_tail b <= 4*32*3^(-16) < 10^(-5).

The five head strides 1,2,4,8,16 have sum u<=3*31=93<=14*T.
Using #480's exact signed score append inequality, the tail
payment is <=(28*10^(-5)+3*10^(-10))*N < (3/10000)*N.
Set C=sum_head b_i+10^(-5). Then the existing weighted square
transport is paid by H=max_(x in B) F(x)/x+3/10000, and the
adverse first moment is paid by the same weighted square as in
#480 (no new stochastic hypothesis).

Similarly #476's deterministic row majorant 32*w^3*3^(-(w-1))
has ratio at most 1/2 at each doubling once w>=4. From w=32
the total omitted normalized V,J,Q is <=64*32^3*3^(-31)<10^(-8).
Use that pad for variance, cubic, and half-quartic ledger as
specified below (the factor two on the quartic pad is safe).
No unbounded dyadic depths are omitted; only the explicit head
calculation changes. The lower variance uses the first five
strides and exact floor lower bound of #476.

## Connection to the literal low-arc integral

Let V=refVariance at exhausting depth, J=#462 cubicBudget,
Q=#462 quarticBudget, R=recoveredReserve, and W=rootQ^lag0,
L=meanLoss-1. The actual #462 weighted comparison (not a
Gaussian model for the joint law) has lower bound

    exp(-V*theta^2/2-Q*theta^4)
    - exp(-R) * (theta^2/2 E[W L^2]
                 + theta^4*J/6 E[W max(0,L)]
                 + theta^6*J^2/72 E[W]).

It is enough to transport the physical-cell bounds
vl*N<=V<=vu*N, J<=J3*N, Q<=2*C4*N, R>=G*N*theta^2/2,
E[W]<=S, E[W L^2]<=S*D^2*N, E[W max(0,L)]<=S*D*sqrt(N).
These use the old q and old reserve (not the new #483 improved
root q, so the latter is not needed for the scalar margin).
Writing s=sqrt(V)*theta and N>=n gives

    q <= 2*C4/(vl^2*n)  (q here denotes Q/V^2, not rootQ)
    c2 = S*D^2/(2*vl)
    c4 = S*D*J3/(6*sqrt(n)*vl^2)
    c6 = S*J3^2/(72*n*vl^3)
    d <= G/(2*vu).

Thus the source lowComparison of #479 follows by nonnegative
multiplication and exponential monotonicity. The cutoff satisfies
s0 <= sqrt(vl*n)/4 <= sqrt(V)/4. The middle rate
dh <= (9/10)*(root-1/n)/vu implies dh*V <= (9/10)*(m*v(z)-1)
since root*z<=v(z). The sharper #479 high payment 1/50000 and
Gaussian tail exp(-d*s0^2)*(s0/(2*d)+1/(4*d^2*s0)) fit exactly
the source_lc_of_polar_scalar guard. The older #480 scalar
formula also remains positive (rate mv-2, payment 1/1000 and
weaker tail), independent of the sharper constants.

This algebra specifies the intended final adapter, not proof
that the referenced candidate Lean lemmas have been accepted.
In particular the actual factor and moment proofs remain
subject to verification; the numerical margin is not itself
a source lower bound. The shift identity is literal:
OuterEndpoints.largeShift m z = mean m z - 1, with
mean=sum_{i<Nat.log 2 m+1} 2*floor(m/2^i)*2^i*p(z^(2^i)).
The same finite dyadic refMean at exhausting depth gives
refMean-k=1; choose depth Nat.log 2 m+1 (>=12 for m>=2048).
Do not truncate the source depth to the five explicit ledger
strides.

## Executed exact independent diagnostic

The #480 original 32-cell minimum was independently reproduced:
130374580397483/625000000000000. Six strides plus breakpoint
maximization and the #479 sharper tail:
3905630185338777/10000000000000000, all 32 pass.
Five strides (the analytic tail just proved), same 32 cells,
old tail/rate: 2717134657059149/10000000000000000; sharper
tail/rate: 3870203304724711/10000000000000000. All 32 pass;
at most 9 saturation points per cell instead of 21 mesh terms.
A 12-cell experiment, j/36..(j+1)/36, with five strides
and the original old tail/rate, passes all 12 with minimum
1040868910313533/10000000000000000 > 1/10; with the sharper
tail/rate the minimum is 525427708249301/5000000000000000.
The 10-cell sharper variant fails one cell, so no claim for it.

Reproducer below, based on the explicitly attributed #480 formula.
Use Python 3 standard library. All acceptance comparisons are exact
rational; float is only for display. D is a checked rational witness
with denominator 1000, not a trusted externally supplied value.

```python
from fractions import Fraction as F
from math import isqrt, factorial
from functools import lru_cache
Q=10**16; M=2048; a=F(1,4)
ws=[1,2,4,8,16]
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);assert x>=0
 return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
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
def TG(d,b,sharp):
 assert d>0 and b>0
 c=2*d*b
 return hi(ex(d*b*b)*(b*b/c+(1 if sharp else 2)*b/c**2+(0 if sharp else 2)/c**3))
def square_budget(Z,n):
 ts=[]
 for w in ws:
  fac=F(32,31) if w==1 else F(1)
  sat=w*fac*(1+Z**w)
  ts.append((sat,2*sat,2*Z**(w-1),2*w*Z**(2*w)))
 C=sum(t[3] for t in ts)+F(1,10**5)
 def num(N):
  U=[min(s,N*c)+p for s,v,c,p in ts]
  V=[min(v,N*c)+2*p for s,v,c,p in ts]
  return (1+C)**2+sum(u*max(0,v+2*sum(U[i+1:])-2)
                       for i,(u,v) in enumerate(zip(U,V)))
 pts=sorted({n}|{t/c for s,v,c,p in ts for t in (s,v)
                  if c>0 and t/c>=n})
 return max(num(x)/x for x in pts)+F(3,10000),len(pts)
def cell(j,cells,sharp):
 l=F(j,3*cells);Z=F(j+1,3*cells);n=max(F(49),M*l)
 H,sz=square_budget(Z,n)
 D=F(isqrt((H.numerator*10**6)//H.denominator)+1,1000)
 assert 0<D and H<=D**2
 rs=[]
 for w in ws:
  x,y=l**w,Z**w
  rs.append(dict(w=w,Vlo=lo(l**(w-1)/(1+y)**2),
                 Vhi=hi(Z**(w-1)/(1+x)**2),
                 Wlo=lo(l**(2*w-1)/(1+y*y)**2),
                 Whi=hi(Z**(2*w-1)/(1+x*x)**2)))
 vl=lo(sum(2*r['w']*r['Vlo']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['Vhi'] for r in rs)+F(1,10**8))
 J3=C4=F(1,10**8)
 for r in rs:
  w=r['w'];vu1=Z*r['Vhi'];vu2=Z*r['Whi']
  den1=1-vu1*min(4,(w*a)**2);den2=1-vu2*min(4,(2*w*a)**2)
  assert den1>0 and den2>0
  J3+=hi(w*w*max(2*r['Vhi']*(1-l**w)/(1+l**w)/den1,
                 8*r['Whi']*(1-l**(2*w))/(1+l**(2*w))/den2))
  C4+=hi(w**3*2*r['Vhi']*vu1/(4*den1))
 S=hi(2/(2-a*a))
 G=2*rs[0]['Vlo']*(1-a*a/12)
 for r in rs[1:3]:
  w=r['w']
  G+=w*(1-F(w,M))*min(2*r['Vlo']*(1-(w*a)**2/12),
                         4*r['Wlo']*(1-(2*w*a)**2/12))
 d=lo(G/(2*vu));dh=lo(F(9,10)*(rs[0]['Vlo']-(1 if sharp else 2)/n)/vu)
 assert 0<vl<=vu<=5 and d>0 and dh>0
 c2=hi(S*D*D/(2*vl));c4=hi(S*D*J3/(6*sl(n)*vl**2))
 c6=hi(S*J3*J3/(72*n*vl**3))
 err=hi(c2*I(d,4)+c4*I(d,6)+c6*I(d,8))
 s0=a*sl(vl*n)
 tail=TG(dh,s0,sharp)+F(1,50000 if sharp else 1000)
 ref=TG(F(1,2),s0,sharp)+I(F(1,2),4)/(12*vl*n)+2*C4*I(F(1,2),6)/(vl*vl*n)
 return lo(F(5,4)-err-tail-ref),D,sz
assert 10*32*F(1,3)**16 < F(1,10**5)
assert 4*32*F(1,3)**16 < F(1,10**5)
assert F(28,10**5)+F(3,10**10)<F(3,10000)
assert 64*32**3*F(1,3)**31<F(1,10**8)
for cells in [32,12,10]:
 for sharp in [False,True]:
  vals=[cell(j,cells,sharp) for j in range(cells)]
  v=[x[0] for x in vals]
  print(cells,sharp,min(v),float(min(v)),sum(x>0 for x in v),max(x[2] for x in vals))
  if cells in [32,12]:assert min(v)>F(1,10)
```

## Verification boundary and next action

The exact-head Research runs actually failed:
#479 run 46624503893 (LiteralRootArc.lean unsolved goals/type mismatches),
#480 run 46624859599 (SignedCarryBellman.lean unused variable and
Lean exit 134), #483 run 46625295045 (RecoveredRootReserve.lean
rewrite/type mismatches and lints). #410 parent is verified; this
does not certify the new branches. The specified #438 could not
be fetched (404). Local command -v lean lake elan gh found no tools;
git ls-remote failed resolving github.com and curl to releases.lean-lang.org
also failed DNS. Consequently no local Lean installation, mandatory
check_research.py, kernel check or axiom audit was possible.
The next kernel action is to repair the exact-head failures, prove
the elementary chord-product inequality and list coverage in the
existing BBFM7BellmanCountMesh API, replace the 20-step mesh with
the verified finite maximum, close the directed scalar soundness,
and compose the actual weighted polar comparison with
source_lc_of_polar_scalar. Prefer the compatible 32-cell grid first.
Do not close #228/#442/#1 or claim terminal proof. No new Lean
candidate or extra unproved premise has been committed in this note.
