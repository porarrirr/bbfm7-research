# Integrated shifted Gaussian curvature without Fourier differentiation

Root #1; task #215; references #149 (Section 5), #158 (Section 6), #199, #208.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Mathematical result

Let J be a finite set of actual paths, with normalized nonnegative weights
w_j, positive relative conditional variances a_j=V_j/V, and real
b_j=(mu_j-k)/sqrt(V). Suppose a_j >= amin > 0, sum w_j a_j <= A, and
sum w_j b_j^2 <= B. No independence of a_j and b_j is required.

For every real x, the elementary inequality cos(b_j x) >= 1-b_j^2*x^2/2
and the positivity of x^2 exp(-a_j*x^2/2) give

    x^2 exp(-a_j*x^2/2) cos(b_j*x)
      >= x^2 exp(-a_j*x^2/2)
           - (b_j^2/2) x^4 exp(-amin*x^2/2).

Jensen for the convex exponential, followed by monotonicity and
sum w_j=1, gives

    sum w_j exp(-a_j*x^2/2) >= exp(-A*x^2/2).

Averaging the first inequality and using this proves the global pointwise
inequality

    sum w_j x^2 exp(-a_j*x^2/2) cos(b_j*x)
      >= x^2 exp(-A*x^2/2) - (B/2) x^4 exp(-amin*x^2/2).

All summands are absolutely integrable on the positive half-line, as are
both polynomial Gaussian terms. Define I(d,r) as the integral from zero
to infinity of x^r exp(-d*x^2). Substitution t=x^2 in Euler's Gamma
integral, valid for d>0 and every natural r, yields exactly

    I(d,r) = (1/d)^((r+1)/2) Gamma((r+1)/2)/2
    I(d,r+2) = ((r+1)/(2*d)) I(d,r)
    I(d,0) = sqrt(pi/d)/2.

Consequently integrating the pointwise lower bound gives

    integral sum w_j x^2 exp(-a_j*x^2/2) cos(b_j*x) dx
      >= I(A/2,2) - (B/2) I(amin/2,4)
       = sqrt(pi/(A/2))/(2*A)
           - (B/2)*3*sqrt(pi/(amin/2))/(2*amin^2)
       = sqrt(pi/2) [A^(-3/2) - (3/2) B amin^(-5/2)].

This is precisely the lower payment (G) in #149 and the analogous
moderate-tilt payment in #158, taking A=1+D/(v_l*N) and
B=A_phase^2/(v_l*N) (or the analogous moderate-tilt values).
Unlike the earlier paper proof, no exact shifted Gaussian Fourier
transform, differentiation under the integral, differentiation of the
Gaussian parameter, signed-factor bound, or convexity lemma for negative
real powers is required. Jensen is applied pointwise before integration,
and the signed error is paid against a common integrable Gaussian.
The external certificate constants therefore need no changes.

## Formalization and evidence

New module Swarm/Contributions/BBFM7IntegratedGaussian.lean contains
candidate theorems:

* moment_integrable, moment_gamma, moment_step, moment_zero,
  moment_two, moment_four: the real half-line integral recurrence and
  exact evaluations, without numerical integration or assumed identities.
* pointwise_budget: deterministic integrated-bound precursor proved
  for every real frequency using Finset Jensen and the cosine bound.
* mixture_moment_budget and mixture_curvature_budget: actual Lebesgue
  integral inequality over Ioi 0 for arbitrary finite nonnegative
  normalized path weights, with explicit integrability and no Gaussian
  integral premise.

The mathematics uses the pinned Mathlib Gamma integral and change of
variables theorems (Mathlib revision
bbcd1968ee6950abe88b85dba6995da346c4b2a8). No protected file was edited.
Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3654 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). This is a verified component,
not a source-level margin or terminal theorem. The actual path moment
bounds, retained-damping and interval certificate replay remain distinct
obligations. Keep #215 and #1 open until the relevant checks pass.
