# Directed integer exponentials and concrete replay of the 512-cell small-tilt certificate

Refs #1, #314, #410, #415, #418. Claim 7303294457.
Base: #410 pinned ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6,
Research 46587606637 success. No protected paths changed.
The intended endpoint remains the same q=0 shift-four source theorem,
with 0<lambda<=1/8, N=m*lambda>=128. This contribution does not assert
the signed integral margin or the terminal theorem.

## A. Eliminate series remainder and huge exact powers

Let Q=10^20, t=a/b>=0, n=2^32 and a<=bn. Set d=bn.
The elementary exponential tangent inequalities at +/-t/n give

    1-a/d <= exp(-a/d) <= d/(d+a).

Compute the natural-number fixed-point seed

    L = floor(Q*(d-a)/d)
    U = ceil(Q*d/(d+a)).

Then perform exactly 32 iterations

    L <- floor(L*L/Q)
    U <- ceil(U*U/Q).

By induction L/Q <= exp(-t) <= U/Q, since all terms are
nonnegative. All intermediate numerators and denominators in the
squaring loop stay bounded by grid-sized integers. No series remainder,
Taylor proof, floating evaluation or enormous exact rational power is
needed. The guard t<=2^32 holds in every actual checker call.
The Lean evaluator provides the coarse safe [0,1] enclosure when a
nonnegative argument exceeds that range.

For sqrt, put n=floor(a*Q^2/b), l=Nat.sqrt(n). Then
l*l<=n<(l+1)*(l+1) and hence l*l*b<=a*Q^2<=(l+1)*(l+1)*b.
This verifies the executable lower l/Q and upper (l+1)/Q.
All bounds hold for the actual real exp/sqrt; they do not accept
an external numerical oracle.

## B. Remove a non-rigorous clipped-mean shortcut

The previous reproducer's geom(r,K) for K>=4096 substituted the
infinite mean r/(1-r) for BOTH finite mean endpoints. In general this
is not a lower bound for the clipped mean: with r=1/2 and K=4096 the
exact clipped mean is 1-2^-4096, strictly below 1, even though rounding
down the infinite mean yields exactly 1. This is a failure of the
general primitive's soundness, not a claim that the previous concrete
cells are false or that an actual source coefficient fails LC.

For Y=min(G,K), G an infinite geometric variable with tail r^i,
the finite tail-sum identities give

    E Y = r*(1-r^K)/(1-r)
    E Y^2 = r*((1+r)-((2K+1)-(2K-1)r)*r^K)/(1-r)^2.

The coefficient of r^K in the second numerator is nonnegative for
0<=r<1, K>=0. For any outward power endpoints l<=r^K<=h, use the
lower mean max(0,r*(1-h)/(1-r)), upper mean r*(1-l)/(1-r), and upper
second moment obtained by replacing r^K with l. Subtract the square
of the nonnegative lower mean from the upper second moment to bound
the variance. This is sound for every finite K. The Lean candidate
proves these scalar identities by induction; connection of the
clipped comparator's tail law to actual source deficit remains separate.

## C. Independent executed exact replay

Starting from the Python block in #415 at
20f976998b0fd66accad5f705a3eeef93f94fa77,
apply the single-layer integrated_reward and secant-only arc patches
from #418 at 9683177ac90f3ef7f3ed3d755355952b35d0d149.
Replace ex and geom by the following. Keep all remaining source and
parameter budgets, including the count bands and pivot cover, unchanged.

~~~python
@lru_cache(maxsize=250000)
def ex(t):
 t=F(t);assert t>=0
 a,b=t.numerator,t.denominator
 k=32
 assert a<=b*(1<<k)
 d=b<<k
 L=(d-a)*Q//d; U=(d*Q+(d+a)-1)//(d+a)
 for _ in range(k):L=L*L//Q;U=(U*U+Q-1)//Q
 return F(L,Q),F(U,Q)

@lru_cache(maxsize=100000)
def geom(r,K):
 assert 0<=r<1 and K>=0
 l,h=powbox(r,K)
 ml=max(F(0),lo(r*(1-h)/(1-r)));mh=hi(r*(1-l)/(1-r))
 e2=hi(r*((1+r)-((2*K+1)-(2*K-1)*r)*l)/(1-r)**2)
 return ml,mh,hi(max(0,e2-ml*ml))
~~~

Executed independently with Python Fraction / natural integer isqrt:
all 128 cells in each of the four bands; all four process exit codes
zero, zero rejected boxes, exact pivot-area checks passed, and every
exp argument satisfied the fixed 32-squaring range guard.

| N band | cells | exact minimum |
|---|---:|---:|
| 128..144 | 128/128 | 233401866795123669/12500000000000000000 |
| 144..208 | 128/128 | 1994983054695413637/25000000000000000000 |
| 208..400 | 128/128 | 31492285729400700379/100000000000000000000 |
| 400..infinity | 128/128 | 18865112774557166381/100000000000000000000 |

Global minimum exceeds 9/500. It occurs at u=[51/64,205/256] in the
first band. The unbounded band uses the inherited normalized
unbounded scalar budget, not sampled upper counts. Run the patched
reproducer with arguments 128 144 128; 144 208 128; 208 400 128;
400 0 128. No floating acceptance tests.

## D. Lean engine and closed proof attempt

BBFM7DirectedExp defines and attempts to prove the actual integer
directed evaluator sound, natural square-root witness soundness,
finite clipped-moment identities and their outward bound.
BBFM7DirectedScalarReplay defines the whole rational scalar algorithm,
not a table of externally computed margins. The four ReplayBand
modules attempt independent closed kernel decisions for every pivot cell
in each count band. Each theorem quantifies a Fin 128 cell index and
uses fin_cases followed by a separate closed kernel decision.
BBFM7DirectedReplayAll combines the four bands.

These files have NOT been compiled locally: no lean, lake, elan or gh,
and git ls-remote fails DNS in the execution environment. Required
local check_research.py and axiom audit could not run. Exact-head
Research CI must check elaboration and whether the full decision
workload fits the runner. The Lean translation has not been executed
or checked against the independent Python program. In particular
do not credit the candidate closed decisions until CI passes.

Even if every scalar decision passes, the source-level table soundness
for logistic, relative dyadic levels, signed deficit budgets, floor
and tail transport, and signed integral assembly (including #418
primitives) remains to be proved. No hlow_margin discharge is claimed.
Keep #314/#1 open.
