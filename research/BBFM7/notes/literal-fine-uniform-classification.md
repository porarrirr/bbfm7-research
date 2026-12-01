# Exact classification of 131 literal fine masks

Root #1; task #258. Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This is a mathematical proof of the classification step of #162 §4 and
a new Lean candidate. It is not the full central curvature theorem.

## Actual factor extraction

Set W=2^s and T=zX. On a sufficient fine path the literal source factor
at level i is (1+T^(2^i))^(2j_i-q_i) (1+T^(2^(i+1)))^(m_i-j_i),
where q_0=q in {0,1,2}, and q_i=0 otherwise. As m_i>=512 and
m_i-j_i<=floor(m_i/2), there are at least 510 retained singleton factors.
Reserve 131 of them at each scale, including after root deletion. For
any depth, the reserved factor is exactly

    [prod_{i<s} (1+T^(2^i))]^131
      = [sum_{u=0}^{W-1} T^u]^131.

This is polynomial identity, including s=0. The remaining factors
have nonnegative coefficients. Write Z=sum z^u, D=sum (z^u/Z) X^u
and U=sum X^u/W, so D(1)=U(1)=1 and the raw fine path is F D^131,
where F is a nonnegative polynomial including Z^131 and all leftovers.

Choose the *fixed* rate p=3/8 for the general certificate and p=9/10
for the near-center certificate, both <=z^W. The polynomial
A=p U and R=D-A have nonnegative coefficients because z^u/Z>=z^W/W.
Their masses are p and 1-p, including z=1; no division by 1-p or
monotonicity of binomial probabilities is required.

## Classification, including the residual distribution

For n>=0 put

    B_n = R^(n+2)+(n+2) A R^(n+1)+choose(n+2,2) A^2 R^n,
    G_0 = 0,
    G_(n+1) = (A+R) G_n + choose(n+2,2) R^n.

By multiplication and the elementary Pascal identity,
(A+R)^(n+2) = A^3 G_n + B_n. Both polynomials have nonnegative
coefficients. Equivalently G_n sums over the position at which the
third pure label occurs, with the remaining masks unclassified.
At n=126 this is the exact 128-mask split. Three untouched masks
remain available even on failure:

    F D^131 = U^3 [F D^3 p^3 G_126] + D^3 [F B_126].

Thus the residual polynomial multiplying three unbiased uniforms is
explicit and nonnegative; likewise the residual multiplying three
tilted uniforms on failure. It can be normalized on a positive-mass
component when needed, or used directly as a subprobability. The
decomposition is conditional on each actual path and can be integrated
against arbitrary path weights, without assuming independent lags.

By evaluation at 1 the exact bad fraction is

    (1-p)^128+128p(1-p)^127+8128p^2(1-p)^126.

For both p values it is strictly less than 10^-20. Exact rational
arithmetic gives displayed approximations 2.24039605556e-23 and
6.59521e-123, respectively. The absolute bad mass bound in the Lean
statement avoids division by the path normalizer. This proves the
classification failure estimate needed by #162 with considerable slack.
It does NOT pay a deficient path, coarse-cutoff failure, or the good
component's shifted coarse second moment; those belong to #183,
#192, #205, and the still-needed end-to-end assembly.

## Lean and evidence

New module BBFM7LiteralUniformClassification, key statements:
- classify (exact arbitrary-n finite classification)
- bad_mass_bound (exact rational budget using ordinary norm_num)
- fine_extract / dyadic_geom (actual all-depth factor extraction)
- sufficient_source_path (actual path exponents and all allowed root
  deletions, literal polynomial composition by C(z)*X).

No protected source was changed. Independent local Fraction diagnostics
checked 270 small polynomial identities, 5 dyadic identities, and both
exact rational 128-label inequalities. These are diagnostics, not kernel
evidence. On this checkout the kernel evidence is the successful command
`python3 scripts/check_research.py --base origin/main`: all 3243 build
jobs completed, `leanchecker` replayed every contribution, and the audit
reported only the standard axioms propext, Classical.choice, and
Quot.sound for the new endpoints. Task #258 supplies the classification
component only; do not close root #1. The actual coarse certificate
replay, full moment/curvature assembly, finite-row bridge, and outer
saddle certificates remain unresolved.
