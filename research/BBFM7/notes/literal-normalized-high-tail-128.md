# Literal normalized high-frequency integral at N >= 128

Root #1, task #314, claim 7303318028. This is the high-frequency
part of the #418 full small-tilt checker, independent of the ongoing
deficit, variance reserve and directed exponential work. Base:
#410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6, Research 46587606637
success. No imports from pending #418. Write N=m*lambda, V=V m lambda,
P=numB(2m), psi=ExactFourier.phase P (exp(-lambda)) k theta.
All bounds are for literal P, any integer k, and 0<lambda<=1/8,
N>=128 (thus m>=1024). The goal is to eliminate high-frequency
analytic obligations, not improve the final certificate margin.

## 1. All-path middle-high arc, 2 lambda <= theta <= 1

Choose the smallest dyadic stride w with w theta >= 1. Then
1<=x=w theta<2 and t=lambda*w<=1, and w<m because m theta>=256.
The actual dyadic layer has M=floor(m/w) groups, each either
two original Bernoulli bits or one merged bit, independently of
which feasible lag path is selected. Write v(t)=exp(t)/(1+exp(t))^2.
The elementary e<=11/4 and e^2<=8 bounds give v(t)>=3/16 and
v(2t)>=8/81. The Taylor lower bound sin y>=y-y^3/6 gives
cos(1)<=13/24 and cos(2)<=-7/18. By cosine monotonicity up to
pi and reflection around pi, cos(2x)<=cos(2) on 1<=x<=2.
Consequently 1-cos x>=11/24, 1-cos(2x)>=25/18.

Each original group pays 2 v(t)(1-cos x)>=11/64>1/8;
each merged group pays v(2t)(1-cos(2x))>=100/729>1/8.
Clipping each bit payment at one preserves the required bound.
The exact pathwise group damping from #410 then pays M/8.
Since m theta>=256, M>=m theta/2-1>=(12/25)m theta.
Hence the actual absolute source phase is bounded by

    |psi(theta)| <= exp(-(3/50)m theta).

No independence of the actual lag variables and no upper row cutoff.

## 2. High arc, 1 <= theta <= pi

Let z=exp(-lambda) in [7/8,1] and t=z exp(i theta). At these
angles cos(theta)<=13/24. The exact unit factor norm identity gives

    |1+t|^2 <= (1+z)^2-(11/12)z
            <= (1+z)^2(1-1/6).

The last inequality uses (1+z)^2<=4 and z>=7/8. Since
1-1/6<=exp(-1/6), the norm ratio is at most exp(-1/12).
Split the actual root sum at h=floor(m/2) as in #410's verified
source transport. Each retained good term has at least m original
unit bits. The total good payment is <=exp(-m/12) times source mass.
For bad terms, root_bad_le and tiltRatio z 1<=3/5<=exp(-1/2)
give ratio^(floor(m/2))<=exp(-m/12) for m>=1024.
Thus

    |psi(theta)| <= 2 exp(-m/12).

In particular this pays the original exp(-m theta/64) high-arc
envelope with ample room, as pi<4.

## 3. Remove the box-specific upper variance entirely

The already proved global V<=2m/lambda implies

    sqrt(N) s <= (3/2)m theta,  s=theta sqrt(V).

Using (3/50)=(3/2)/25 and theta<=pi<4, the above two
literal bounds imply exactly the #418 normalized envelopes:

    2lambda<=theta<=1: |psi|<=exp(-sqrt(N)*s/25),
    1<=theta<=pi:     |psi|<=2exp(-sqrt(N)*s/80).

No outward upper variance bound is needed for these implications.
These are pointwise bounds for every actual supported path in
the first arc, and a root-cut weighted bound in the second arc.

## 4. Pay the actual integral, not just the phase

Put E(c,a)=exp(-c*a)*(a^2/c+2*a/c^2+2/c^3).
For c>0 and 0<=a<=b, the derivative of -E(c,s) is
s^2 exp(-c*s); the finite integral equals E(c,a)-E(c,b)
<=E(c,a). No separate improper-integrability or tail-limit proof.
This is exactly the r=2 tailexp expression in #415/#418.

Use the actual normalized multiplier
2V(1-cos(s/sqrt V))<=s^2 and positivity. For any outward LOWER
enclosures 0<=A<=lambda sqrt V, 0<C<=sqrt N, the two actual
normalized arcs are subsets of the relevant upper-payment ranges,
starting at 2A and 8A respectively (lambda<=1/8).
The final original-variable integral inequality is

    V^(3/2) integral_{2lambda}^pi 2(1-cos theta) |psi(theta)| dtheta
       <= E(C/25,2A)+2 E(C/80,8A).

In the #418 checker take A=sqrtlo(N0*v_l), C=sqrtlo(N0)
(where N0 is the cell's lower N endpoint). This matches the
two tail terms without changing any of the 512-cell arithmetic.
The normalized integral substitution is explicit in the code.

## 5. Evidence and limits

New Lean module BBFM7LiteralHighTail128, with the named endpoints
literal_middle_phase, literal_high_phase, normalized_middle_tail,
normalized_high_tail, normalized_high_arcs_payment,
normalized_tail_substitution, literal_high_integral_payment.
Both actual high-arc analytic premises are replaced by proofs
in this candidate. The lower enclosure comparisons and outward
rational evaluation of E still belong to the scalar certificate.
No 512-cell kernel replay or unconditional hlow_margin is claimed.

The proof adapts the verified #410 pointwise dyadic and root-cut
source transports; only elementary constants, chosen angular layer,
normalization and actual integral payment are new. No existing
module, protected source, verification code or target modified.
Local toolchain check: lean/lake/gh missing; git ls-remote failed
with Could not resolve host: github.com. Consequently mandatory
local check_research.py and axiom audit were not executed.
This is an uncompiled proof candidate; require exact-head Research CI,
then independent review, before treating any Lean endpoint as accepted.
Keep #314 and #1 open.