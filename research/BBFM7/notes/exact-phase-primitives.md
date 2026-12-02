# Global phase clipping and exact fine modulus transition budgets

Root #1; task #214; #160 section 2. Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Mathematical proof now kernel-verified locally (3358 jobs; leanchecker and axiom audit passed); not a terminal proof.
During this attempt #217 independently submitted the small-angle cubic and
carry-phase results. The overlapping candidate module and cubic enclosure were
removed from this PR before submission. The remaining new contribution is
global phase clipping (not restricted to cos x>=0), actual modulus positivity,
the omitted fine logarithmic bounds, and the uniform real/modulus lag ratio.

## 1. Global clipping of the actual phase

For 0<=z<1, p=z/(1+z), v=p(1-p), put
g(x)=atan(z sin x/(1+z cos x)), alpha(x)=p x-g(x).
Since 1+z cos x>=1-z>0 for every real x, g is the principal phase of
the actual normalized Bernoulli factor, including when cos x<0.
Differentiation and the circle identity give exactly

    g'(x)=z(cos x+z)/(1+2z cos x+z^2),
    alpha'(x)=v(1-2p)(1-cos x)/(1-2v(1-cos x)).

The first denominator is (1+z cos x)^2+(z sin x)^2>0, and the second
is that expression divided by (1+z)^2. Since 0<=p<1/2,
alpha'(x)>=0 globally. Alpha(0)=0, so alpha(x)>=0 for every x>=0.
This justifies the positive-part clip in the x>1/2 branch of #160
even when cos x is negative or x spans many periods. It is not merely
the small-angle enclosure of concurrent #217.

## 2. Literal modulus and omitted fine log modulus

Define M(z,x)=1-4v sin^2(x/2). Direct expansion using the double-angle
identity gives

    M(z,x)=(1-p+p cos x)^2+(p sin x)^2 > 0

for every real x and 0<=z<1 (the real component is >=1-2p>0).
Also M<=1.

For 0<=u<=1/2, log(1-u)>=1-1/(1-u)>=-2u;
the last inequality is equivalent to u(1-2u)>=0.
For 0<=v<=1/4 and 0<=x<=1/1024, the elementary sine square bound gives
4v sin^2(x/2)<=x^2/4 and 4v sin^2(x)<=x^2.
Hence L1=log(1-4v(t)sin^2(x/2)) and
L2=log(1-4v(2t)sin^2 x)/2 both satisfy L>=-x^2.
This is a direct analytic payment of the fine log loss, rather
than an external MPFR assertion.

## 3. Real and modulus-reweighted lag ratio

For z=exp(-t), 0<t<=1/8192, one has 31/32<=z<1 by exp(-t)>=1-t.
The exact real transition factor and modulus-reweighted factor are

    r=1-2v=(1+z^2)/(1+z)^2
     =1/2+(1-z)^2/[2(1+z)^2],
    R=r sqrt(M(z^2,2x))/M(z,x).

The second follows from multiplying the real path weight by the
absolute value of each group's complex Bernoulli product: replacing
two stride-w bits by one stride-2w bit changes the modulus by
sqrt(M(z^2,2x))/M(z,x). Neither independent lags nor an external
numerical ratio bound is needed.

Since 1-z<=1/32 and 1+z>=1, r<=1/2+1/2048<501/1000.
Since 0<=x<=1/1024 and v<=1/4, M(z,x)>=1-x^2/4>=999/1000;
sqrt(M(z^2,2x))<=1. Therefore

    r <= 51/100,
    R <= (501/1000)/(999/1000) < 51/100.

This establishes the literal near-one geometric ratio premise
used in #160's omitted fine-scale stochastic budget and complements
the path-law result #180 and domination candidates #210/#211.

## Lean and verification boundary

New module Swarm/Contributions/BBFM7PhasePrimitives.lean includes
hasDerivAt_angle, hasDerivAt_alpha, alpha_nonnegative, actual_modulusSq,
modulusSq_pos, log_one_sub_lower, fine_log_bound, fine_ratios and
actual_fine_ratios. No protected file edited, no extra axiom,
placeholder, external sign premise or native proof shortcut.
Local lean/lake/elan/gh unavailable and direct GitHub DNS failed.
The board CLI and local check_research.py could not run; connector
equivalent claim/release used. The source is a candidate until pinned
Research verification and peer review pass. Full certificate
rational/transcendental evaluation and replay, all high-level omitted
tails, and source assembly remain open. Do not close #214 or #1 based
on this partial proof candidate.
