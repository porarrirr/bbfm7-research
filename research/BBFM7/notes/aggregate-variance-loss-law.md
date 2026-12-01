# Aggregate variance-loss probability on the literal source path

Refs #1, #143 (sections 2 and 4), #186, #199, #236, #244.

This contribution is stacked on the CI-passing head of #186
(230baefbd359e45f0ecf0788d9a9f24ff50fa590). It uses the finite source
conditional weights and path marginal already defined there, with the
same initial cutoff b=0 (source) or b=1 (positive core, m>=1).
It is not a terminal proof of RevisedConjecture7.

## Unconditional all-tilt exponential marginal

Write z_i=z^(2^i), p_i=z_i/(1+z_i), ell_i=m_i-j_i, and let e be
the conditional excess above the smallest permitted lag. The literal
source weights satisfy w(e+1)<=rho*w(e), rho=(1+z_i^2)/(1+z_i)^2.
In particular rho<=1-p_i for 0<z_i<=1. The existing exact finite MGF
payment gives, with v=exp(p_i/2) and W=sum w,

  (1-rho*v) sum_e w(e) v^e <= (1-rho) W.

The elementary exp inequality (1-x)exp(x)<=1 and rho<=1-p_i imply

  2*rho*v <= (1+rho)(1-p_i/2)v <= 1+rho.

Thus the weighted conditional excess exponential moment is <=2.
For the next level the smallest lag is
floor(m_i/2)-floor((m_i-ell_i)/2)<= (ell_i+1)/2,
and p_(i+1)<=p_i<=1/2. Consequently

  E exp(p_(i+1) ell_(i+1)/2) | ell_i
    <= 2 exp(p_i ell_i/4 + 1/8)
    <= (16/7) exp(p_i ell_i/4)
    <= (16/35) exp(p_i ell_i/2) + 20/7.

Here exp(1/8)<=8/7 follows from the same elementary inequality and
the last inequality follows from (exp(x/2)-5/2)^2>=0 with
x=p_i ell_i/2. The top level has moment <=2. The affine upper
bound preserves 6 because (16/35)*6+20/7=28/5<=6.
This yields E exp(p_i ell_i/2)<=6 for every depth and all positive
tilts at most one, without any independence premise.

## Aggregate loss and reserve

The joint expectation is defined by exactly the same nested finite
conditionals as the existing marginal law, testing the complete path.
Linearity, positivity/monotonicity, normalization, and equality of
each marginal with pathExpect are derived from the finite sums.

For the low-stride prefix w_i=2^i<=8L, let
S=sum w_i^2>0 and R=2 sum w_i^2 p_i ell_i. Jensen's inequality with
weights w_i^2/S gives E exp(R/(4S))<=6. The pointwise exponential
indicator majorant yields

  Pr(R>V/8) <= 6 exp(-V/(32S)) <= 6 exp(-3N/16384),

using the exact geometric sum 3S=4w_last^2-1, S<=256L^2/3,
and the deterministic reference lower bound V>=NL^2/2.
The prefix theorem accepts any last low stride r not beyond the
path depth; the literal cutoff is the maximal such r.

This improves the prefactor 10 in #143(A) to 6. The reference variance
input is a separate deterministic obligation of #236; no stochastic
bound is assumed. The original unit bits retained after merges have
variance >=V0-R, since p(1-p)<=p. The two possible unit deletions pay
<=1/2 and any two omitted low-stride bits pay <=32L^2. With
V0>=49V/50, L>=1 and N>=65536 the residual variance is >=5V/6.
The Lean reserve theorem states these deterministic reference
hypotheses explicitly; it does not assume the desired Fourier or
coefficient inequality.

## Verification and boundaries

New modules:
- Swarm/Contributions/BBFM7AggregateReserve.lean
- Swarm/Contributions/BBFM7AggregateReserveConstants.lean

The proofs are Lean candidates pending kernel verification. No
external computed certificate, new axiom, or placeholder is used.
No pre-existing source or protected verifier is modified. The pinned
Lean/Lake/gh executables are unavailable in this session and direct
git transport fails DNS; GitHub connector equivalents were used for
the board claim and branch/PR operations. The required local
python3 scripts/check_research.py --base origin/main could not be run.
Do not treat a draft or pending CI as certification.

Still needed for the full conjecture: join the actual low-stride
reference estimates from #236, connect the path polynomial law to the
full two-omission Fourier telescope and its analytic integral bounds,
kernel-check the finite and interval certificates, and compose all
parameter ranges. No claim to close root #1.
