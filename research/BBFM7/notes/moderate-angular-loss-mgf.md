# Moderate signed polar: angular-loss MGF without exceptional paths

Refs #1, #446, #410, #478. Base is the exact audited #410 head
`ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6`.
This is an independent replacement of the bad-event angular recovery
in #478, not an additional assumption on its moments. No claim that
the entire moderate curvature theorem has yet been kernel checked.

## Mathematical derivation

At a literal source node of tilt z, prefix a and row m, the chosen lag
is L=m-a+E. The already proved geometric excess estimate applies to the
actual normalized conditional weight: with r=rho(z), x>=0 and r exp(x)<1,

    E[exp(x E) | prefix] <= (1-r)/(1-r exp(x)).

Here r=(1+z^2)/(1+z)^2; there is no independent geometric surrogate.
For 0<=t<=a2 and T>=0 with a2*T<1-r, exp(t*T)<=1/(1-t*T) yields

    E[exp(t*T*L) | prefix]
      <= exp(t*T*(m-a) + t*r*T/(1-r-a2*T)).

Indeed the excess bound is <=1+r*t*T/(1-r-t*T)
<=1+t*r*T/(1-r-a2*T)<=exp(t*r*T/(1-r-a2*T)).
In particular the prefactor is exactly one at frequency zero.

For nonnegative deterministic layer charges c_i, the loss is
H=sum_i c_i L_i. Compute slopes backwards, starting T_d=0:

    T_i = c_i + T_(i+1)/2,
    K = sum_i [T_(i+1)/2 + r_i*T_i/(1-r_i-a2*T_i)].

The exact child prefix is floor((m-L)/2). Its forced lag satisfies

    floor(m/2)-floor((m-L)/2) <= (L+1)/2.

Backward induction on the literal joint expectation therefore proves
E exp(t*H) <= exp(t*(K+T_0*(m-a))). At the source a=m this is exp(t*K).
No lag independence, no previous-row log-concavity, no marginal
Markov/union-bound step, and no assumed stochastic moment.

At frequency theta set t=theta^2. For a pair of original bits at
stride w the angular cost is 2 v (1-cos(w theta)); for a merged bit
it is u (1-cos(2w theta)). If r_i^rate*t is below the original cost
and (r_i^rate-c_i)*t below the merged cost, the literal characteristic
modulus A is <= exp(-R*t+t*H), where R=sum_i floor(m/w_i)*r_i^rate.
For any nonnegative adverse phase cost P (in particular the signed
polar P of #478), the clipping at two gives the pointwise bound

    A min(2,P) <= exp(-R*t) P + 2 exp(-R*t)(exp(t*H)-1).

Using the actual MGF, followed by exp(x)-1<=x exp(x), gives

    E[A min(2,P)] <= exp(-R*t) E[P] + 2*K*t*exp(-(R-K)*t).

This replaces the entire exceptional-event term of the #478 angular
recovery by a smooth Gaussian-weighted theta^2 correction.
The Lean modules AngularLossMGF and AngularLossSource propose
formalizations of the conditional estimate, backward induction, and
literal-modulus endpoint. The only remaining inputs there are
deterministic angular inequalities and denominator guards (and
nonnegativity of the selected payoff); the stochastic bound is proved
from the actual conditional law.

## Uniform continuous interval arithmetic

Use the original #478 consecutive closed 115 cells, not a new grid.
For cutoff a=ai/256, set a2=a^2. On each cell with w*a<=2, v and u
are directed lower bounds on the logistic variances at z^w and z^(2w).
The half-angle bound sin(x)>=x*(1-x^2/6) for 0<=x<=2 gives

    A_i=2*v*(1-(w*a/2)^2/6)^2,
    B_i=4*u*(1-(w*a)^2/6)^2.

The rate for an unselected layer is w^2*min(A_i,B_i)/2 and c_i=0.
For a selected layer choose w^2*A_i/2 when A_i>B_i and charge
c_i=w^2*(A_i-B_i)/2; if A_i<=B_i keep the same baseline.
All later layers can have zero rates and charges, since their true
angular cost is nonnegative. Appending zeros leaves K and T unchanged.
Use the upper geometric ratio 1-2*v and the directed cell lower rates.
K is monotone in the ratios for positive denominators. The guard
a2*T_i<1-r_i is checked by exact rational arithmetic.

For m>=M=2048 the original variance bounds are vl*m<=V<=vu*m.
With R/V>=dr and K/V<=kap=K/(vl*M), set s=sqrt(V)*theta.
Since 2*(1-cos theta)<=theta^2, the new normalized integrated additive
cost is at most

    2*kap*I(dr-kap,4),

where I(d,j) denotes the Gaussian half-line moment. The old payment
was 2*bad*I(d0,2), and its other adverse terms use rate old_d.
Choose a mask with dr>=old_d so those other terms can only improve.
For the 115 original cells, the new payment is no larger than the
old payment in 86 cells. For the remaining 29 it increases by less
than 111/10000, uniformly; all 115 pass dr-kap>0. This compares to the
original published exact minimum 1263150111535398489/10^20,
leaving >1/1000 after the possible increase (including rounding).
It does not independently replay the original carry moment optimizer
or the full signed polar integral, and it is not a proof of that
reported minimum. The same physical region is covered, not a wider one.

## Executed exact rational damping diagnostic

The following standalone Python 3 code uses only standard-library exact
Fraction arithmetic for all comparisons. The cells are copied from
`signed-reference-polar-replay.md` at #478 exact head
`087e74dd050ef3f9f7e23ef6df5245fff3d44b61` (unused moment depth omitted).
The output floats are display-only. The original full moment calculation
is intentionally not executed here.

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
CELLS=[
 (0,128,39,18),
 (128,256,37,16),
 (256,384,36,16),
 (384,512,34,16),
 (512,640,33,16),
 (640,768,31,14),
 (768,896,30,14),
 (896,1024,29,14),
 (1024,1152,28,14),
 (1152,1280,27,14),
 (1280,1408,26,14),
 (1408,1536,25,14),
 (1536,1664,24,16),
 (1664,1792,23,16),
 (1792,1920,22,16),
 (1920,2048,21,14),
 (2048,2176,20,14),
 (2176,2304,19,14),
 (2304,2432,18,14),
 (2432,2560,18,14),
 (2560,2624,17,14),
 (2624,2688,16,14),
 (2688,2752,16,12),
 (2752,2816,16,12),
 (2816,2880,15,12),
 (2880,2944,15,12),
 (2944,3008,15,12),
 (3008,3072,14,12),
 (3072,3136,14,12),
 (3136,3200,13,14),
 (3200,3264,13,14),
 (3264,3328,13,12),
 (3328,3392,12,12),
 (3392,3456,12,12),
 (3456,3520,12,12),
 (3520,3552,11,12),
 (3552,3584,11,12),
 (3584,3600,11,12),
 (3600,3616,11,12),
 (3616,3632,11,12),
 (3632,3640,11,12),
 (3640,3648,10,12),
 (3648,3656,10,12),
 (3656,3664,10,12),
 (3664,3672,10,14),
 (3672,3680,10,14),
 (3680,3688,10,14),
 (3688,3696,10,14),
 (3696,3704,10,14),
 (3704,3712,10,14),
 (3712,3720,10,14),
 (3720,3728,10,14),
 (3728,3736,10,14),
 (3736,3744,10,14),
 (3744,3752,10,14),
 (3752,3760,10,14),
 (3760,3768,10,14),
 (3768,3776,10,14),
 (3776,3784,10,14),
 (3784,3792,10,14),
 (3792,3800,10,14),
 (3800,3808,9,14),
 (3808,3816,9,14),
 (3816,3824,9,14),
 (3824,3832,9,14),
 (3832,3840,9,14),
 (3840,3848,9,14),
 (3848,3856,9,14),
 (3856,3864,9,14),
 (3864,3872,9,14),
 (3872,3880,9,14),
 (3880,3888,9,14),
 (3888,3896,9,16),
 (3896,3904,9,16),
 (3904,3908,9,16),
 (3908,3912,9,16),
 (3912,3916,9,16),
 (3916,3920,9,16),
 (3920,3924,9,16),
 (3924,3928,9,16),
 (3928,3932,9,16),
 (3932,3936,9,16),
 (3936,3940,9,16),
 (3940,3944,9,16),
 (3944,3948,8,16),
 (3948,3952,8,16),
 (3952,3956,8,16),
 (3956,3960,8,16),
 (3960,3964,8,16),
 (3964,3968,8,10),
 (3968,3972,8,10),
 (3972,3976,8,10),
 (3976,3980,8,10),
 (3980,3984,8,10),
 (3984,3988,8,10),
 (3988,3992,8,10),
 (3992,3996,8,10),
 (3996,4000,8,10),
 (4000,4004,8,10),
 (4004,4008,8,10),
 (4008,4012,8,10),
 (4012,4016,8,10),
 (4016,4024,8,10),
 (4024,4032,8,10),
 (4032,4040,8,10),
 (4040,4048,8,10),
 (4048,4056,8,10),
 (4056,4064,8,10),
 (4064,4072,8,10),
 (4072,4076,8,10),
 (4076,4080,8,10),
 (4080,4084,8,10),
 (4084,4088,8,10),
 (4088,4092,8,10),
 (4092,4096,8,10),
]
def compute(cell):
 l,u,ai,b=cell;lo=F(1,3)+F(5*l,9*4096);hi=F(1,3)+F(5*u,9*4096);a=F(ai,256)
 rows=[]
 for i in range(9):
  w=2**i;x,y=lo**w,hi**w
  p,P=dn(x/(1+x)),up(y/(1+y));q,R=dn(x*x/(1+x*x)),up(y*y/(1+y*y))
  v,V=dn(p*(1-p)),up(P*(1-P));uu,U=dn(q*(1-q)),up(R*(1-R))
  rows.append((w,p,v,V,uu,up(1-2*v)))
 vl=dn(sum(2*w*v*(1-F(w,M)) for w,p,v,V,uu,r in rows));vu=up(sum(2*w*V for w,p,v,V,uu,r in rows)+pad)
 d0=F(0);gain=bad=F(0);gains=[];coef=[];rs=[]
 for w,p,v,V,uu,r in rows:
  if a*w>2:break
  A=2*v*(1-(a*w/2)**2/6)**2;B=4*uu*(1-(a*w)**2/6)**2
  d0+=w*(1-F(w,M))*min(A,B)/(2*vu)
  f=1-F(w,M)-F(w*b,M)/p
  if A>B and f>0:
   gain+=dn(w*f*(A-B)/(2*vu));bad+=up(3*ex(F(b,2)))
  gains.append(w*(1-F(w,M))*max(F(0),A-B)/(2*vu))
  coef.append(w*w*max(F(0),A-B)/2);rs.append(r)
 d0=dn(d0);old_d=d0+gain;old_pay=2*bad*I(d0,2)
 opts=[]
 for mask in range(1<<len(coef)):
  t=F(0);K=F(0);g=F(0)
  for i in reversed(range(len(coef))):
   K+=t/2;t=t/2+(coef[i] if mask>>i&1 else 0)
   if t*a*a>=1-rs[i]:break
   K+=rs[i]*t/(1-rs[i]-t*a*a)
   if mask>>i&1:g+=gains[i]
  else:
   dr=dn(d0+g);kap=up(K/(vl*M));dd=dr-kap
   if dd>0:opts.append((dr,2*kap*I(dd,4),mask,kap))
 best=min((y for y in opts if y[0]>=old_d),key=lambda y:y[1])
 return old_d,old_pay,best
assert len(CELLS)==115 and CELLS[0][0]==0 and CELLS[-1][1]==4096
assert all(a[1]==b[0] for a,b in zip(CELLS,CELLS[1:]))
res=[compute(c) for c in CELLS]
delta=max(y[1]-old for _,old,y in res)
assert delta<F(111,10000)
assert F(1263150111535398489,10**20)-F(111,10000)-F(2,Q)>F(1,1000)
print(len(res),sum(y[1]<=old for _,old,y in res),
      float(delta),float(min(y[0]-y[3] for _,_,y in res)),
      float(max(y[3] for _,_,y in res)))
```

Executed result (115 original cells, no failed cell):
`115 86 0.01101115584462225 0.35001316040640407 0.00623594185946549`.
The lower-bound comparison is conditional on the original #478 scalar
margin, not a newly checked full curvature bound.

## Audit status / remaining work

The repaired branch was compiled locally with `lake build Swarm` and then
replayed with `python3 scripts/.check_research_isolated.py --base origin/main`.
Every one of the 48 contribution modules was replayed in a fresh kernel
process; the endpoint/axiom audit reported `BBFM7: open`. The isolated replay
script is a local memory-bounding harness only and is intentionally untracked;
it does not skip any contribution module. Require exact-head Research CI;
keep draft, #446 and #1 open. No protected files changed.
Remaining: formalize directed coefficient/guard transport and the
115-cell exact replay in Lean, connect the positive signed-polar phase
and moment ledger, integrate and discharge the actual coefficient LC
endpoint. No terminal witness or unconditional full-domain LC is
asserted. The parent #410 is kernel-audited; the comparison #478 is
not an audited dependency of these two new modules.
