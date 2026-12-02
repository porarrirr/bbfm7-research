# Literal directed quadrature, closed coverage, and parameter-free cross payment

Root #1, task #314, claim 7304586464.
Base #418 pinned head 9b38ff354aec3292f8f64501774bceca348b8604,
Research verification 46598402793 successful.
The original #422 scalar evaluator is pinned at
1cb6923a12538215182ddb238f26d8b8b42baf75 (its scalar file blob
57836466b00a420f97a400c49b57830da09ae821 is also present in #431).
DirectedExp is taken from #431 e2ff5a87ea99ef52822f945e6b7d400f1c307a0a
with only the three diagnostic-driven lint repairs from failed #430
run 46600008845. No executable scalar budget, threshold, rounding
rule, or margin predicate is changed. No replay-band module is
imported or asserted accepted. All paths are additions relative to
main, which remains 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## A. A real domain issue: positive damping is not enough

With Q=10^20 the unchanged evaluator divides by
sqrtDown(d)=floor(Q sqrt(d))/Q. For d=1/(4Q^2)>0 this is zero.
Lean rational division by zero returns zero, so gaussianI(d,0)
returns zero while the actual integral is strictly positive.
It is incorrect to assert its soundness for every positive rational d.

The actual checker avoids this issue without changing any guard:
if down(x)>0, then floor(Qx)>=1, hence down(x)>=1/Q.
In particular every positive damp is >=1/Q. An active reward extra
is positive and increases the damping. Reference damping amin/2
is at least 8/25 by the original amin>=16/25 guard.
For any d>=1/(2Q), if sqrtDown(d)=0, sqrtRound_sound would imply
sqrt(d)<=1/Q, hence d<=1/Q^2<1/(2Q), a contradiction.
This replaces a potential per-cell nonzero denominator premise by a
single exact analytic consequence of the existing guards.

## B. Actual executable quadratures, no independent numerical oracle

For J_r(d;[a,b])=integral_a^b s^r exp(-d*s^2), set
v=(b^(r+1)-a^(r+1))/(r+1),
w=((b^(r+3)-a^(r+3))/(r+3)-a^2 v)/(b^2-a^2).
For 0<=a<b, 0<=w<=v by the checked #418 secant_mass_bounds.
Therefore both upper exponentials may be rounded independently:
J_r <= expUpper(d*a^2)*(v-w)+expUpper(d*b^2)*w.
The identical rational expression followed by up is #422 secant.
At a=b both sides are zero. arc splits exactly at (a+b)/2.

For even powers the actual #422 gaussianI/tail list fold obeys
the exact positive recurrence
J_(r+2)(d;[a,infinity)) =
  (a^(r+1)*exp(-d*a^2)+(r+1)*J_r(d;[a,infinity)))/(2d).
Every coefficient is nonnegative. At a=0 the base is
sqrt(pi/d)/2 <= (887/1000)/sqrtDown(d), from pi<3.1416 and
the nonzero grid result. At a>0 the minimum of that whole-line
upper bound and exp(-d*a^2)/(2da) is an upper bound by the verified
upper Mills inequality. The recurrence remains upper after every up.
The exponent parity actually used by margin is r=2,4,6,8; the proof
covers all even r including zero. No lower Mills subtraction.

BBFM7DirectedQuadratureSoundness contains down_positive_grid,
sqrtDown_positive_of_half_grid, secant_sound, arc_sound,
gaussianI_sound_even, tail_sound_even, moment_interval_sound_even.
The last theorem connects the actual rational moment to an arbitrary
actual finite subinterval of its finite or half-infinite envelope,
rather than an intermediate shadow evaluator.

## C. Continuous coverage including clamped/empty slabs

For every pivot 1/2<=u<=1, apply an induction over adjacent closed
unit intervals to x=256u-128 in [0,128]. This supplies i<128 with
(128+i)/256<=u<=(129+i)/256, including u=1. The four exact
N bands cover [128,infinity), including the entire none half-line.
No sampled parameter coverage is inferred.

For a moving interval [L,U], let clip(x)=max(L,min(U,x)).
If clip(x)<clip(y), then x<=clip(x) and clip(y)<=y:
if x>clip(x), x>U and clip(x)=U, contradiction;
if clip(y)>y, y<L and clip(y)=L, contradiction.
If the two clipped endpoints agree, their integral vanishes and
no erroneous containment premise is imposed.

With A<=S=lambda*sqrt(V)<=U (when U exists), low edges 0..8 are
(9/32)*i*A/8, and edge 9 is (9/32)*S. Middle edges are the
clamped sequence with beta=9/32,5/16,6/16,...,32/16, followed
by exact 2*S. There are 9 low and 29 middle slabs; the last
(2,2) checker pair pays the moving final interval, not a repeated
fixed interval. BBFM7DirectedSlabGeometry proves low_partition
and middle_partition, including the angular upper endpoints.

## D. Remove the free Young parameter and selected-layer witness

Suppose C<=An*J and for EVERY T>0 the verified same-law Young
payment is C<=Ap^2*J/(2T)+T*K/2. With nonnegative Ap,J,K
and R>0, R^2>=J*K, the usual choice T=Ap*J/R gives C<=Ap*R
when Ap,J>0. If Ap=0 or J=0 and C>0, choose T=C/(K+1).
Then T*K<=C, so C<=C/2, contradiction.
This removes the existential positive-T input even in the zero
cases, with no independence or product-measure argument.
Taking R=sqrtUp(J*K) gives precisely the actual
up(min(An*J,Ap*sqrtUp(J*K))) in #422. The rational exponential
tail formula is also bounded directly by its unchanged tailExp2.

BBFM7DirectedCoverageCross contains cell_cover, middle_grid_literal,
clipEdge_contained, moment_clipped_sound, directed_cross_sound,
tailExp2_scalar_sound.

For reward, the numerical fold initializes J=moment(d) and
takes min with each active row's outward chord upper bound.
All active fractions f lie in [0,1] if pl>=0 and N/tu-1>0.
Active c>0 and d+c>=d. The verified pointwise angular comparison
F(s)<=f*s^r exp(-d*s^2)+(1-f)*s^r exp(-(d+c)*s^2)
can be integrated over the actual interval and paid by the two
literal rational moments. A fold invariant then gives
integral F <= reward(gs,...), independent of which row minimizes it.
BBFM7DirectedRewardFold.reward_interval_sound_even is this exact
loop transport. There is no new integrated-payoff hypothesis:
its remaining pointwise angular comparisons and row inequalities
are the physical table transports #417/#428 must supply.

## E. Independent executed exact arithmetic guard audit

Executed Python Fraction/isqrt (never floating-point acceptance):
512 cells, 19,456 base damping checks, 50,240 active reward checks.
min damping = 2943363515174805029/20000000000000000000;
min amin = 64442819654456823149/100000000000000000000;
min reference damping = 64442819654456823149/200000000000000000000;
min positive reward increment = 365979668783061/50000000000000000000.
Tiny-d example 1/(4*10^40) indeed gives sqrtDown=0.
This is a denominator and guard audit, NOT a complete replay
of cellMargin or a kernel proof.

Reproducer, from scratch (the functions below are the corresponding
parts of the unchanged directed evaluator):
~~~python
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
Q=10**20

def lo(x): return F(x*Q//1,Q)
def hi(x): return -lo(-x)
@lru_cache(None)
def expbox(x):
    if x<0 or x>2**32: return F(0),F(1)
    a=x.numerator; d=x.denominator*2**32
    l=Q*(d-a)//d; h=(Q*d+d+a-1)//(d+a)
    for _ in range(32):
        l=l*l//Q; h=(h*h+Q-1)//Q
    return F(l,Q),F(h,Q)

def sqrt_down(x):return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def sinc(x):return 1-x*x/6+x**4/120-x**6/5040

def row(a,b,j):
    w=F(2**j,4096); tl=a*w; tu=b*w
    yl=expbox(tu)[0]; yh=expbox(tl)[1]
    pl=lo(yl/(1+yl)); ph=hi(yh/(1+yh))
    p2l=lo(yl*yl/(1+yl*yl))
    vl=lo(pl*(1-pl)); vh=min(F(1,4),hi(min(F(1,2),ph)*(1-min(F(1,2),ph))))
    v2l=lo(p2l*(1-p2l))
    return j,tl,tu,pl,vl,vh,v2l

def groups(rs,B):
    for j,tl,tu,pl,vl,vh,v2l in rs:
        if j<9 or (B is not None and B*tu>2):continue
        o=lo(2*vl*(1 if B is None else sinc(B*tu/2)**2))
        g=lo(4*v2l*(1 if B is None else sinc(B*tu)**2))
        yield tl,tu,pl,o,g

def damp(gs,N,omit,vu):
    return lo((sum(lo(tl*min(o,g)*(1-tu/N)/2) for tl,tu,pl,o,g in gs)-F(9*omit,32*N))/vu)

def check():
    B=F(9,32); slabs=[B]+[F(i,16) for i in range(33) if F(i,16)>B]
    assert slabs==[B]+[F(i,16) for i in range(5,33)]
    min_d=None; min_r=None; calls=0; cells=0; min_amin=None; min_extra=None; reward_count=0
    for i in range(128):
        rs=[row(F(128+i,256),F(129+i,256),j) for j in range(19)]
        vu=sum(hi(2*tu*vh) for j,tl,tu,pl,vl,vh,v2l in rs)+F(1,8192)+F(1,10**8)
        for N in (128,144,208,400):
            gs0=list(groups(rs,None))
            amin=(lo(2*damp(gs0,N,0,vu)) if N==400 else lo(sum(lo(tl*min(o,g)*(1-tu/N)) for tl,tu,pl,o,g in gs0)/vu))
            min_amin=amin if min_amin is None else min(amin,min_amin)
            assert amin>=F(16,25)
            for d in [amin/2]:
                assert d>=F(1,2*Q) and sqrt_down(d)>0
                min_r=d if min_r is None else min(min_r,d)
            opts=[(min(B,B*(i+1)/8),2) for i in range(9)]+[(bu,0) for bu in (slabs[1:]+[F(2)])]
            for beta,omit in opts:
                gs=list(groups(rs,beta)); d=damp(gs,N,omit,vu)
                assert d>0 and d>=F(1,Q) and sqrt_down(d)>0
                min_d=d if min_d is None else min(min_d,d)
                calls+=1
                for tl,tu,pl,o,g in gs:
                    for power in (1,2):
                        c=lo(power*tl*max(F(0),o-g)*(1-tu/N)/(2*vu))
                        m0=F(N)/tu-1
                        f=F(1) if pl==0 else min(F(1),hi(F(3,2)/(pl*m0)))
                        assert m0>0 and 0<=f<=1 and c>=0
                        if c>0 and f<1:
                            assert d+c>=F(1,Q) and sqrt_down(d+c)>0
                            min_extra=c if min_extra is None else min(min_extra,c)
                            reward_count+=1
            cells+=1
    bad=F(1,4*Q*Q)
    assert bad>0 and sqrt_down(bad)==0
    print('cells',cells,'base_damping_checks',calls,'reward_checks',reward_count)
    print('minimum_damping',min_d, 'minimum_amin',min_amin,'minimum_reference_damping',min_r,'minimum_positive_reward_increment',min_extra)
    print('tiny_d_counterexample',bad,'sqrtDown',sqrt_down(bad))
if __name__=='__main__':check()
~~~

## F. Verification boundary

Local Lean, Lake and gh are absent and direct git ls-remote fails
DNS. Mandatory check_research.py, kernel replay, and axiom audit
could not be run locally. The four new proof modules are UNCOMPILED
Lean candidates. The inherited #422 scalar primitives also require
successful exact-head CI. The mathematical derivations above and
executed guard audit are not that verification. No terminal theorem,
no full 512-cell margin acceptance, and no hlow_margin discharge
is claimed. Remaining actual row/angular/deficit transports and
literal low/middle/high/reference assembly must be completed and
verified. Keep #314 and #1 open.
