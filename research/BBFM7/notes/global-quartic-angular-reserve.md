# Global fourth-moment angular reserve (effective count 20,000)

Refs #1, #314, #228, #410. Claim 7309031700. Stack pinned to the
Research-successful #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(runs 46587606637, 46608039804), not to an unchecked candidate.

## New analytic mechanism

For each literal path list, write W for its variance, B4 for the sum
of p_b |w_b|^4, V for reference variance and N=m lambda. The old
low-arc estimate drops all terms above lambda*w=2 in its group reserve.
Instead use the global cosine inequality (valid for every real x):
1-cos x >= x^2/2-x^4/24. Then the actual total angular reserve A is
at least W theta^2/2-B4 theta^4/24. No angular truncation, no assumption
on how often high strides occur, and no independence of the lags.

The checked #410 dependencies give W >= 3V/5,
lambda^3 B4 <= (3382/315)m and V >= (23/20)m/lambda for N>=128.
Consequently theta <= 9lambda/32 implies

A >= [3/10-(3382/315)(20/23)(9/32)^2/24] V theta^2
  = (221931/824320) V theta^2 >= (4/15)V theta^2.

The literal logistic identity gives p_b=1/(1+exp(lambda*w_b)),
w_b>=0. With t=lambda*w_b, v_b<=exp(-t) and t^2 exp(-t)<=2
(the quadratic Taylor lower bound on exp), every angular payment
is at most (9/32)^2 < 2/25. Thus even after deleting any two factors,
the retained damping is bounded by
exp(4/25) exp(-(4/15)V theta^2) <= (6/5)exp(-(4/15)V theta^2).
This improves both constants in #410's (7/5)exp(-V theta^2/5).
The proof uses the actual list and actual variance reserve, not a
new comparison distribution.

## Source endpoint

At N>=20000 the existing joint mean-loss bound is available and
log N / N <= 1/2000. The normalized Gaussian sixth/eighth integrals
at exponent 4/15 are at most 200 and 2600 using pi<4. The exact
signed error budget is at most

(6/5)(9/(24*20000)+(11/2)(1/2000)(4/6))*200
 + (6/5)(16/(72*20000))*2600 = 23/48 < 12/25.

The #410 Gaussian lower bound works unchanged at N>=20000:
the scaled endpoint is at least 40 and its supporting plane already
uses N>=20000. Its normalized lower bound is 27/50-2/1000.
Middle and high arcs are at most 1/1000 each by elementary exponential
bounds; in the middle use exp(5)^3>=10^6 and N^(3/2)>=2800000,
in the high use the ninth Taylor term with m>=160000.
The resulting certified-target normalized margin is 7/125.

The endpoint is unconditional_outer_lc_20k: literal numB(2m) coefficient
log-concavity for 0<lambda<=1/8, N>=20000, 0<=S<=5 and
k=refMean-S/lambda. There is no assumed curvature or moment inequality.
If verified, it removes the full strip 20000<=N<100000 from the
remaining certificate coverage; it does not prove N<20000, moderate
or large tilt, or the root conjecture.

## Evidence and limitations

Python Fraction checked 14 exact scalar comparisons, all true:
angular coefficient, angular cap, exponential prefactor, exp5 and
exp10 lower bounds, Gaussian moments, signed error, total margin,
scaled endpoint, middle-tail power and exponential checks, and
high-tail Taylor coefficient. This is not a kernel proof.

Added three Lean files only and this note. The adapted integral
proofs are attributed to #410 and use new constants and the new
literal angular bound. Local lean/lake/gh unavailable, direct git
network failed, so mandatory local verifier and new axiom audit
could not run; connector fallback and draft PR only. All proofs
are candidates until exact-head Research verification succeeds.
Do not merge or close #314/#1 on the arithmetic checks alone.
