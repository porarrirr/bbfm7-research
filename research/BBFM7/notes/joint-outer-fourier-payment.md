# Joint displacement and signed Fourier error for the actual outer saddle

Root #1; task #263, #143 §§3–7, #240, #292, #199, #246.
Stack on #292 head 60e9350f6ed9461e51e9a2a73148423f2acfbe94
(Research run 46556041934 success). Include the unchanged #240
BBFM7AggregateLoss.lean blob 2ac7571f0a7c717be46293d8c022aa6c508bdda7
(Research run 46551642644 success). Both use the identical
BBFM7JointLagMoments.lean blob 219aea05d44c449547d4f97bacd2a2f280e4794a.
No already-integrated source or dependency is modified.

## New mathematical connection

Let E be the literal recursively normalized joint lag expectation from
#240 with d levels, initial capacity m, a=m, and root cutoff b.
It is positive, normalized and linear, and its marginal at index i<d
is exactly the conditional pathExpect used by the verified #292.
No stochastic independence of actual lags is asserted.

For arbitrary real payoffs f,g, positivity gives
0 <= E[(f-t*g)^2] = E[f^2]-2*t*E[f*g]+t^2*E[g^2].
If E[g^2]>0 choose t=E[f*g]/E[g^2]; if E[g^2]=0 and E[f*g]!=0
choose t=(E[f^2]+1)/(2*E[f*g]) to contradict positivity.
Hence E[f*g]^2 <= E[f^2]E[g^2], including zero moments.
If E[f^2]<=A^2 and E[g^2]<=B^2 with A,B>=0, then
E[(f+g)^2] <= (A+B)^2. Induction gives the finite sum plus
deterministic offset, without any independent-lag or covariance premise.

Put p_i=p(z^(2^i)), p(t)=t/(1+t), w_i=2^i, Q_i=p_i(1-p_i),
and ell_i the actual lag. For q deleted unit factors, the exact
conditional-mean deficit and signed variance displacement are
  delta = q*p_0 + sum 2*w_i*(p_i-p_(i+1))*ell_i,
  vdiff = sum w_i^2*(4*Q_(i+1)-2*Q_i)*ell_i - q*Q_0.
These follow algebraically by replacing two stride-w_i bits by one
stride-2*w_i bit; actual deletion availability is q<=2*(m-ell_0).
For every positive tilt z<=1, 0<=p_(i+1)<=p_i<=1/2, so
0<=delta<=q*p_0+sum 2*w_i*p_i*ell_i and
|4*Q_(i+1)-2*Q_i|<=4*p_i, Q_0<=1/4.
Thus the actual joint payoffs satisfy
  E[delta^2] <= (q*p_0+sum 2*w_i*sqrt(E[(p_i*ell_i)^2]))^2,
  E[|vdiff|] <= q/4+sum 4*w_i^2*E[p_i*ell_i].
The marginal identities from #240 link every expectation on the
right to the literal #292 pathExpect.

In particular for z=exp(-lambda), split the finite range at d with
h remaining levels and exp(-lambda*2^d)<=1/4. The #292 low/high
sums give the actual joint bounds E[delta^2]<=M^2 and
E[|vdiff|]<=B, with
  M=q*p_0+(7/4)*sum_(i<d)2^i+53/(4*lambda)+4*m*exp(-lambda*2^d),
  B=q/4+6*sum_(i<d)4^i+8*m*2^d*exp(-lambda*2^d).
These are finite source-payoff bounds, not postulated joint moments.

## Good/bad Fourier averaging with the cross term intact

Let R=2 sum wret_i^2*p_i*ell_i, S=sum wret_i^2>0, and bad
be R>=V/8. By the verified #240 actual joint law,
Pr(bad)<=3 exp(-V/(32S)). The root cutoff and subsequent floor
intervals are explicit in the new Admissible predicate, so pointwise
bounds need hold only on supported paths. No evaluation on impossible
lags or impossible deleted root factors is required.

Suppose err is the actual signed conditional Fourier comparison
error, and the pointwise good and bad estimates are respectively
  |err| <= D*(U+(|theta*delta|+T)^2/2+|theta^2*vdiff|/2)
  |err| <= K.
Here D,U,T,K are nonnegative deterministic bounds. The good envelope
is nonnegative also on bad paths, hence pointwise
  |err| <= D*(U+(|theta*delta|+T)^2/2+|theta^2*vdiff|/2)
            + K*1_bad.
Triangle and the finite square-add inequality prove
  |E err| <= D*(U+(|theta|*M+T)^2/2+theta^2*B/2)
              + 3*K*exp(-V/(32*S)).
In particular the cross term is NOT doubled by separately paying
the squares. For #143 use D=exp(-3*s^2/8) on the low arc,
U as the fourth remainder, T as the third remainder, with
s=theta*sqrt(V); #246 supplies retained damping when its deterministic
reference reserve and good-event conditions hold. A different good/bad
pointwise convention or strict boundary can be weakened to this one.

This removes the stochastic phase/variance and reserve probability
premises of the averaging step. It does NOT yet identify the literal
polynomial's normalized Fourier error with err, prove the pointwise
good/bad estimates or Gaussian replacement for that err, establish the
full scalar cutoff normalization, or perform the signed integral.
Those remain necessary to obtain the unconditional outer curvature
theorem and the exact terminal target. No claim that this result alone
covers any new coefficient index is made.

## Lean endpoints

BBFM7JointDisplacement.lean:
- joint_cauchy, joint_square_add, joint_square_sum
- actual_mean_deficit_square, actual_variance_displacement_abs
- actual_split_mean, actual_split_variance

BBFM7JointFourierPayment.lean:
- joint_mono_admissible (literal root interval)
- joint_fourier_error_payment
- actual_split_fourier_payment (instantiates both split budgets and
  actual_retained_bad_probability, leaving only pointwise and cutoff
  conditions).

## Exact diagnostics

Executed independently with Python Fraction, m=1..16, z in
{1/8,1/3,3/4,1}, q=0,1,2, full path depth, root j>=1 for q>0.
192 actual source/core distributions, 24080 literal mean and variance
identities, and all joint bounds and signed error payments passed.
Use actual unnormalized path weight product r_i^ell_i (the omitted
full-path factors and unit deletions cancel in normalization).
For each path compute means/variances also directly from the actual
counts 2*(m_i-ell_i)-q*1_(i=0), ell_i and strides w_i,2*w_i.
The finite L2 test uses an outward rational square-root upper bound
(floor(sqrt(floor(x*10^12)))+1)/10^6; the exact Cauchy proof above
does not use this approximation. The error test uses D=1/3, U=1/5,
T=2/7, K=2, bad=ell_0>m/2, positive error K on bad, negative good
envelope on good. These checks are diagnostics, not kernel evidence.

Local lean/lake/gh are absent and git ls-remote fails DNS.
The required local python3 scripts/check_research.py --base origin/main
was not runnable; branch/claim/report use connector equivalents.
The new Lean code is a candidate pending pinned Research CI and
independent review. No new axiom, placeholder, native proof shortcut
or protected edit is intended. Keep #263 and root #1 open.
