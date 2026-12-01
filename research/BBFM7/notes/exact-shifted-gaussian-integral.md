# Exact signed shifted Gaussian Fourier curvature

Root #1; task #215; claim 7300355471. Refs #149, #317, #322, #341, #344, #347.
Independent on main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
No numerical threshold extension, no new assumptions on path independence.
The new Lean source is a candidate until exact-head kernel verification.

## Mathematical proof

For d>0 and b real, put g(x)=exp(-d*x^2), C=integral_R g(x)cos(bx),
S=integral_R x*g(x)sin(bx), T=integral_R x^2*g(x)cos(bx).
Pinned mathlib already proves fourierIntegral_gaussian (complex full-line).
Taking the real part and converting the positive complex square root
gives C=sqrt(pi/d)*exp(-b^2/(4d)).

All polynomial Gaussian moments used here are integrable on R by
integrable_rpow_mul_exp_neg_mul_sq. Multiplication by sin or cos preserves
integrability by the absolute-value bound one. The following primitives
and their derivatives are therefore integrable:

    (g sin(bx))' = b*g*cos(bx) - 2d*x*g*sin(bx)
    (x*g*cos(bx))' = g*cos(bx) - 2d*x^2*g*cos(bx) - b*x*g*sin(bx).

Use mathlib integral_eq_zero_of_hasDerivAt_of_integrable, whose proof
establishes the two vanishing boundary limits, not a new premise.
Then b*C-2d*S=0 and C-2d*T-b*S=0, whence

    T = (1/(2d)-b^2/(4d^2))*C.

The curvature integrand is even and integrable, so its integral over
(0,infinity) is T/2. At d=a/2 (a>0) the exact result is

    I(a,b) = sqrt(pi/2)*(1/sqrt(a))^3*(1-b^2/a)*exp(-b^2/(2a)).

There is no differentiation under the integral and no absolute-value
replacement of a potentially negative curvature. The result holds for
every b, including b^2>a. Finite sum linearity proves mixture_exact for
the same arbitrary weights and both path coordinates; no independence
or positivity of the weights is needed for the equality.

## Use in the #344 budget

Set r=1/sqrt(a), x=b^2/a. For a>=16/25, r<=5/4. Multiplying the
#344 scalar inequality by a>0 gives

    r^3*(1-x)*exp(-x/2) >= 1 - (3/2)*(a-1) - (13/5)*b^2.

Apply this to each summand in mixture_exact with the actual normalized
nonnegative path weights, not an auxiliary independent distribution.
For E[a]<=1+D/(vl*N) and E[b^2]<=A^2/(vl*N), the exact budget is

    sqrt(pi/2)*(1-3D/(2vl*N)-13A^2/(5vl*N)).

This proves the analytic integral and averaging step mathematically;
#344's scalar module and the actual source moment instantiation remain
separate kernel dependencies. #344 exact-head run 46572263869 failed on
noncomputable C/K and an elementary exponent cancellation; these are
reported in its thread. This PR intentionally targets main, not its
failed head. No protected or pre-existing modules changed.

## Verification boundary

Local lean/lake/gh absent; git ls-remote failed DNS resolution.
The mandatory local check_research.py command cannot be run in this
container. Connector branch, commit, and draft CI are the fallback.
Require exact-head Research verification, leanchecker and peer review.
Do not infer a kernel proof from this note or the existing 2651
external interval checks. Actual centered source path, signed Taylor
and angular bounds, interval replay and all-tilt coverage are still
open. Keep #1 and #215 open until the appropriate criteria are met.
