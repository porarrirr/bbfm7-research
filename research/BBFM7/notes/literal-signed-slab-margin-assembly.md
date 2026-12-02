# Signed small-tilt margin: literal analytic assembly

Claim: #314, comment 7303487100. Base: exact #421 head
`dd8395effa03b3ec57d99592b99dc9a54464db2d`. Five new contribution modules and this note relative to that base,
plus diagnostic-driven repairs to the inherited high-tail module. Research draft; not
a kernel-verified proof. No protected theorem or target changes.

## What the new argument establishes (proof candidate)

For N=m*lambda >=128, 0<lambda<=1/8, at the shift-four saddle,
use s=sqrt(V)*theta and M(s)=2V(1-cos(s/sqrt(V))). The literal
source signed error has exactly three normalized contributions
F4, Fpair, Fcross, obtained by linearity of the actual jointExpect.
No replacement of the source by independent lags is made.

For a fixed enclosing slab let d>0, c>=0, 0<=f<=1 be its
group-minimum damping, selected-layer additional damping and
upper lag fraction. The angular witness is a collection of
lower original/merged group payments, not a Fourier bound.
On the actual intersection of this slab with the source arc,
the retained product is bounded by exp(-d*s^2)*W(s,l), where
W(s,l)=exp(-c*s^2*(1-lagFraction(l))). The chord inequality on
[0,1] gives E[W] <= f+(1-f)exp(-c*s^2). The same argument
gives the squared-reward chord with 2c. A different minimizing
layer can be selected for each of the fourth, pair, cross,
middle, Gaussian-tail and lattice terms. In particular the
power-two reward can choose its layer independently.

Write J(d,a,b,n) for the exact real upper-only quadrature
of s^(2*n) exp(-d*s^2): two secants in s^2 when b is finite,
or the positive half-line recurrence when b is absent.
The reward payment is f*J(d)+(1-f)*J(d+c); the squared-reward
payment replaces c by 2c. The secant weights are proved
nonnegative; the tail recurrence retains its nonzero lower
boundary. Neither a signed subtraction of Mills approximations
nor a non-verified numerical integral enters the assembly.

For the mixed term, X=max(0,lambda*meanLoss-4)/scale stays
in the same joint expectation as W. Pointwise Young implies

    X W <= X^2/(2T) + T W^2/2      (T>0).

After integration this pays
min(An*J, Ap^2*J/(2T)+T*K/2), where E[X]<=An,
E[X^2]<=Ap^2 and K is the squared-reward payment. The separate
scalar witness theorem chooses T=Ap*J/L when Ap,J,L>0 and
J*K<=L^2, yielding the checker bound Ap*L. The first-moment
branch does not need any reward. This avoids multiplying
expectations or assuming lag independence. The zero cases
require a separate witness or using the first-moment branch.

## Exact assembly

Let R=sqrt(V), s0=R*9*lambda/32. The low arc is split into
actual ordered slabs, and the middle arc into actual ordered
slabs between s0 and 2*lambda*R. Each has an enclosing
numerical interval. Zero-width clamped slabs may lie outside
their original numerical envelope: they cost zero and do
not need an angular cutoff or actual-endpoint containment.
Only the enclosing interval itself must be well ordered.
For nonempty slabs, their right endpoint divided by R must
not exceed the angular beta*lambda cutoff.

The Gaussian reference is paid from the signed full Gaussian
score, using the actual group reserve and second displacement
moment. Subtract its absolute tail and lattice defect:
0 <= s^2-M(s) <= s^4/(12V). Thus no positivity of the signed
Gaussian integrand is assumed in paying the lattice defect.

The candidate endpoint `hlow_margin_from_scalar_certificate`
has the precise old hlow_margin conclusion at S=4, not a
different curvature inequality. Its scalar budget premise is

    b4*sum Jreward(6) + b3^2/2*sum Jreward(8)
    + bx*sum min(An*J,Ap^2*J/(2T)+T*K/2)
    + sum middleReward(2)
    + expTail(C/25,2A)+2*expTail(C/80,8A)
    + gaussianTailReward(2) + latticeReward(4)/(12V)
    <= (1253/1000)*(1-3*D0/2-13*A0^2/5).

Here A<=lambda*R and C<=sqrt(N), so the two high tails are
exactly #421's original-source payment. D0 and A0^2 are
upper bounds for E[varShift/V] and
E[((lambda*meanLoss-4)/(lambda*R))^2]. The exact weighted
change of variables cancels V^(3/2)>0 and restores the old
integral statement. `actual_signed_error_integrable` also
supplies the separate integrability premise of the existing
terminal finite-window bridge.

The following modules hold the corresponding Lean candidates:
* BBFM7SlabSourceBounds: literal angular and Gaussian group
  recovery, actual lag fractions, selected-layer chord.
* BBFM7SlabQuadrature: exact real secant/tail quadrature.
* BBFM7SignedSlabPayments: three actual low errors, middle
  source tail, Young witness, arbitrary ordered slab sum.
* BBFM7SignedGaussianClosure: signed score, Gaussian
  reference-tail and lattice payments.
* BBFM7SignedMarginAssembly: independent component partitions,
  empty clamped slabs and the exact hlow_margin conclusion.

## Remaining obligations and limitations

This removes *free integrated-payoff assumptions from the
analytic assembly candidate*, not all hypotheses of the
problem. In particular the theorem still requires
`SlabsOK`, `AngularOK`, `GaussianOK`, moment comparisons,
and the explicit scalar budget inequality. They are not
asserted to follow from a Boolean acceptance result yet.

The #422 directed rational replay needs a theorem mapping
its concrete floor/ceiling row estimates to these witnesses,
including positive denominators, nonnegative floors, the
selected reward minimum (including its unrecovered branch),
and outward quadrature comparison. The unbounded band needs
the scaled displacement estimates. #423 and #424 concern
these actual-source moment obligations; #420 concerns the
variance reserve. The exact 512-cell kernel decisions must
be accepted and their coverage and cast transport verified.
A positive external numerical margin alone is insufficient.

#418's exact-head CI failed. #421 run 46594116507 subsequently
failed with six elaboration/linter diagnostics in LiteralHighTail128.
The phase inequalities literal_middle_phase and literal_high_phase
had printed the standard three axioms; the integral module as a
whole was not accepted. The six reported diagnostics have proposed
repairs in this branch. Their success is not yet verified. #422 was
still in progress at the last check. Local Lean/Lake/gh are unavailable and git
network access failed; no local compilation, kernel acceptance
or axiom audit is claimed for the new modules. They contain
explicit proof scripts and print-axiom audit commands, and
must be verified/repaired by exact-head CI before any use as
accepted lemmas. In particular this is not a claim that
hlow_margin has been proved without conditions or that
RevisedConjecture7 is solved.
