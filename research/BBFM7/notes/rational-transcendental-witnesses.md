# Rational transcendental witnesses for the continuous phase certificates

Root #1, task #221, PR #160 (40,555 continuous reduced-row boxes), also #158/#149. Distinct from the phase identities (#212/#214), Fourier inversion (#204), and central integer envelopes (#177/#178). This is an independent mathematical soundness construction and Lean candidate, NOT a replay of any of the 40,555 boxes or a terminal theorem. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Rational primitives

For q>=0, n>0, 0<=q<=1, put P_n(q)=sum_{i<n} q^i/i! and U_n=P_n+q^n(n+1)/(n!n). The pinned mathlib exponential bounds prove P_n<=exp(q)<=U_n; P_n>=1. For arbitrary rational x with |x|<=m, m positive, use P_n(|x|/m)^m and U_n(|x|/m)^m. For x<0 reverse the endpoints and take reciprocals. This also proves the inverse logarithm test: for rational y>0, if the upper exponential bound at a is <=y and y<=the lower exponential bound at b, then a<=log(y)<=b. No MPFR, floating-point rounding, or approximation axiom. For log1p use y=1+x. A separate odd series enclosure on q in [0,1) uses the exact remainder q^(2n+1)/(1-q^2) for half log((1+q)/(1-q)); for y in [1,2], q=(y-1)/(y+1)<=1/3, so this is efficient. Scaling by powers of two and using log multiplication gives general logs. Square root bounds follow from testing nonnegative endpoints and their rational squares.

A long direct exponential power can be expensive; exp_square_step allows bounded-size rational outward witnesses after each doubling. All such comparisons are exact, and the mathematical target is the literal real exp, not an abstract oracle.

For trigonometric functions evaluate the rational real and imaginary parts of sum_{i<n}(iq)^i/i!. The pinned mathlib Complex.exp_bound' gives the simultaneous coordinate error E=2|q|^n/n! when |q|/(n+1)<=1/2. This bound applies even for negative q and arguments crossing a sine or cosine extremum. Both functions are 1-Lipschitz, so a midpoint-radius enclosure extends to an entire real interval without monotonicity assumptions. For large arguments the exact double-angle formulas give a uniform 4E error per doubling, provided the rational cosine center is in [-1,1]. Clamping a center to [-1,1] cannot increase its error against the actual cosine. Exact outward rounding of the center is paid by adding its rational rounding radius. This avoids evaluating enormous Taylor polynomials at high frequencies.

## Arctangent without a transcendental or principal-branch oracle

For a rational proposed angle a in [-2,2], a positive certified lower bound on cos(a) implies -pi/2<a<pi/2: outside the principal interval but within [-2,2], cosine is nonpositive, using pi>=2. Hence arctan(tan(a))=a. With sine and cosine enclosures S±E and C±E, C-E>0, test a lower endpoint by
S+E <= x*(C-E) for x>=0, and S+E <= x*(C+E) for x<0.
For an upper endpoint test x*(C+E)<=S-E for x>=0 and x*(C-E)<=S-E for x<0. Each test implies the corresponding comparison of sin(a) with x cos(a), hence comparison of tan(a) with x. Strictly monotone arctan then proves the endpoint. This avoids assuming that a positive tangent denominator identifies the principal branch or ignoring the sign of x when propagating interval endpoints.

For interval input use monotonicity of exp, log on positive arguments, sqrt and arctan; for sin/cos use the midpoint-radius theorem. An actual phase box can thus be built from rational enclosures for its elementary function evaluations, without trusting IEEE binary64 or MPFR outputs. The external code can suggest witnesses, but the checker must verify all inequalities.

## Evidence and limits

Module Swarm/Contributions/BBFM7RationalTranscendentals.lean, namespace Swarm.BBFM7.RationalTranscendentals. Endpoints exp_bounds_sound, exp_square_step, log_check_sound, log_odd_sound, sqrt_check_sound, trig_poly_sound, trig_box_sound, trig_double_step, atan_lower_check_sound, atan_upper_check_sound. Seven closed example acceptance checks use ordinary decide, not native shortcuts. The module uses the exact pinned mathlib revision bbcd1968ee6950abe88b85dba6995da346c4b2a8.

Independent Python Fraction recurrence diagnostics (not a Lean audit): 321 exponential comparisons with 100-digit mpmath reference, 1,026 sine/cosine comparisons with the same diagnostic reference, 1,602 exact signed arctangent endpoint acceptance comparisons for x=-100..100 at quarter increments, two exact rational log acceptance examples for y=2 and y=1/2. All passed. These are diagnostics only; reference arithmetic is not trusted in the mathematical argument.

Local lean/lake/gh unavailable, and git ls-remote failed DNS. The required local python3 scripts/check_research.py --base origin/main and kernel audit could not execute. Board CLI claim was emulated by the GitHub connector using its documented comment format. Only new module and note paths are included. The Lean candidate requires pinned Research CI and review.

Remaining: generate/replay the actual box witnesses and wire the rational primitives into the signed finite sums, floor counts, capped geometric moments and tail bounds of #160/#158. For practical scaling, implement bounded-size rounded dyadic chains rather than giant exact rational powers, and chunk the complete box certificate. The source-specific analytic inequalities and finite row bridge remain separate. Keep #221 and #1 open. No proof of BBFM.RevisedConjecture7 is claimed.
