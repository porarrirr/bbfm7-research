# Literal reference variance and retained-stride reserve (issue #234)

Status: independent mathematical proof, Lean candidate awaiting pinned
Research verification. No new curvature theorem or terminal proof is claimed.

The reference variance in #143 section 3 is
V(m,lambda) = sum_{i=0}^{floor(log2 m)} 2 floor(m/w_i) w_i^2 v(lambda*w_i),
where w_i=2^i, p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)).
The exact floor capacity satisfies m-w_i <= floor(m/w_i)w_i <= m.

## A finite telescoping proof of the upper bound

On t>=0, p is antitone and belongs to [0,1/2], so v is antitone.
Its exact expression is exp(t)/(1+exp(t))^2. Differentiating p
gives p'=-v; the ordinary real mean value theorem proves
(t-s)v(t) <= p(s)-p(t) for 0<=s<=t, including s=t.
Taking s=t/2, the finite dyadic sum telescopes:

    sum_{i=0}^{d-1} t 2^i v(t 2^i) <= 2 p(t/2) <= 1.

This proves lambda V <= 2m directly, without a numerical integral,
infinite-series convergence, or a lower bound on lambda. Also v<=1/4
and sum_{i=0}^{floor(log2 m)} w_i <2m give V<=m^2 for m>0.

## Small-tilt lower bound

For 0<lambda<=1 and m lambda>=65536 choose the actual dyadic scale
w such that 1/2<u=lambda*w<=1. This exists by crossing 1 in the
doubling sequence. At w,2w,4w the true floor capacities are all
at least 15m/16 after multiplication by their respective strides.
For t>=0 and exp(t)<=E, E>=1, the elementary cross-product
(a=exp(t)) gives v(t)>=E/(1+E)^2, since
a(1+E)^2-E(1+a)^2=(E-a)(aE-1)>=0.

Use exp(1)<=11/4, exp(2)<=8, exp(3/4)<=11/5,
exp(3/2)<=5, exp(3)<=21 (the first and third follow from the
finite Mathlib exponential remainder bound at n=4; the others by powers).
If u>=3/4 use the two scales with v(u)>=3/16, v(2u)>=8/81.
Then lambda V/m >= (15/8)(3/4)(3/16+2*8/81)>1/2.
Otherwise use all three with v(u)>=1/5, v(2u)>=5/36,
v(4u)>=1/24, giving
lambda V/m >= (15/8)(1/2)(1/5+2*5/36+4*1/24)>1/2.

## Retained reserve for small tilt

For x>=8, f(x)=x exp(-x) is at most 8 exp(-8):
exp(x-8)>=1+(x-8) and hence x<=8 exp(x-8).
Moreover f(2x)/f(x)=2 exp(-x)<=1/4.
The finite dyadic tail beginning at any x>=8 is therefore
at most (4/3) f(x)<= (32/3) exp(-8).
By exp(1)>=8/3 (the sum through degree 3 of the positive
exponential series), exp(-8)<=(3/8)^8.
Since v(x)<=exp(-x), the actual omitted variance T from strides
w_i>8/lambda satisfies

    lambda T <= 2m (32/3)(3/8)^8 <= m/100.

Combined with lambda V>=m/2, this gives T<=V/50, the exact
49/50 retained reference fraction in #143 section 4. The bound
includes arbitrary depths, including a tail that is empty.

## Large tilt and reserve

For lambda>=1 let z=exp(-lambda)<=3/8.
The unit-stride term alone supplies V>=m z because (1+z)^2<=2.
For t>=2 the sequence f(t)=t exp(-lambda*t) has doubling ratio
2 exp(-lambda*t)<=2(3/8)^2<1/2. Thus
sum_{i>=1} 2^i z^(2^i) <= 4 z^2, understood as a bound on
every finite partial sum. Therefore V<=2m(z+4z^2)<=5mz.
If the omitted stride exceeds 8, it is at least 16. For t>=16,
f(t)<=16 exp(-16lambda) by the same tangent inequality and
the doubling ratio is at most 1/2. The omitted variance is
at most 64m z^16<=mz/50, using 64(3/8)^15<=1/50.
Hence the 49/50 reserve also holds for every lambda>=1,
even without the additional effective-count threshold.

## Validation

Exact Python Fraction diagnostics: 8 groups of rational budget
checks passed. Independent numerical diagnostics on 548 row/tilt
pairs (including rows around powers of two and m up to 2^80+3)
passed. These checks are diagnostic only; no inference to the
infinite domain is made from sampling.

The new Lean module BBFM7ReferenceVariance contains the actual
finite sum and theorems variance_small_upper, variance_small_lower,
variance_global_upper, small_reserve, variance_large_upper,
variance_large_lower, large_reserve. No new axioms or placeholders,
no protected-source edits. Local lean/lake/gh are unavailable;
direct git ls-remote fails DNS resolution. Connector-equivalent
board operations used. The mandated local check_research.py could
not be run. The Lean code and transitive axiom audit must pass CI
before claiming kernel verification.

Next: run python3 scripts/check_research.py --base origin/main
on a pinned checkout and repair any elaboration failures, then
instantiate the retained product and averaged Fourier budgets.
This removes a specific analytic premise at mathematical level;
the actual path lag estimates, full Fourier comparison, interval
certificates and terminal theorem are separate.
