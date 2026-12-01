# Actual all-depth dyadic path and modulus-law bridge

Refs #1, #86, #105, #158, #160, #162, #165, #172, #175, #176.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This contribution is a source-level Lean proof candidate, not a verified
terminal theorem or a proof of the analytic curvature certificates.

## Literal source identification

For capacity m, cutoff a<=m and scale w, define S(d,m,a,w) by S(0,...)=1
and
    S(d+1,m,a,w) =
      sum_{j=0}^a (1+X^w)^(2j)(1+X^(2w))^(m-j)
                         S(d,floor(m/2),floor(j/2),2w).

The exact two-level factorization from #105, stated using only main
imports here, gives
    S(d,m,a,w) = prefixNumerator(m,a)(X^w), provided m<2^d.

This is an identity of actual integer polynomials, not an assumed model.
At a=m,w=1 it is numB(2m). Root j=0 forces every further j to be zero.
The root path equals prefixNumerator(m,0), which equals the literal
hBPartition of the all-ones partition by induction with
summand_appendTwo. Removing that path and deleting two unit factors
from each retained root gives rootCore(d,m). In particular
    numB(2m) = hBPartition(2m,allOnes) + (1+X)^2 rootCore(d,m).
Uniqueness by cancellation identifies this with #86's core using its
existing core_identity and zeroBlock_allOnes; no LC/PC hypothesis.

## Tilted finite law and excess tails

At real z>=0, take r(w)=(1+z^(2w))/(1+z^w)^2. At an arbitrary depth
the actual evaluated path sum equals the all-singleton reference
evaluation times the recursive mass
    Z(d+1,m,a,w)=sum_{j=0}^a r(w)^(m-j) Z(d,floor(m/2),floor(j/2),2w).
The positive-core law is precisely the root restriction j>=1;
the scalar (1+z)^(-2) cancels in conditional probabilities.

The same recursion works for arbitrary nonnegative ratios. For any
lower cutoff lo and valid upper cutoff a, the conditional excess above
the minimum lag is a-j. The event a-j>=h corresponds to j+h<=a. Shift
each retained index j to j+h: the power of r contributes exactly r^h,
the remaining completion is monotone in the upper cutoff floor(j/2),
and the shifted indices form a subset of the full range. Therefore
    eventMass/totalMass <= r(w)^h
when the total mass is positive. Empty events, including h>a, are
explicitly zero, not silently affected by saturating natural subtraction.
No independence or measure-theoretic coupling is used.

## Actual complex-modulus weights (additional distinct contribution)

For t=z exp(i theta), use A(w)=|1+t^w| and B(w)=|1+t^(2w)|.
For each actual local factor the norm is exactly A(w)^(2j)B(w)^(m-j).
The modulus path law sums these individual product norms, NOT the norm
of the summed polynomial. With A nonzero the arbitrary-factor
normalization theorem gives the exact reference baseline times Z with
ratio B/A^2. Thus the same finite conditional tail inequality holds
for the modulus-reweighted law, including ratios >=1 (then the bound
is harmless and a deterministic cap is needed for useful moments).
In #160's notation this ratio is exactly r_i exp(L2_i-L1_i):
real normalization cancels the common reference factors. The root
deletion multiplies every retained path norm by the same factor.

This closes the mathematical path-identification/finite-tail step.
It does not certify the full complex phase estimates or continuous
interval enclosures of #160, or the central curvature certificates
of #162. In particular, the explicit sum-of-path norms and the
positive-core complex normalization still need integration with the
Fourier inversion and actual moment estimates.

## Diagnostics and parallel work

Independent Python integer-polynomial recurrence and exact Fraction
checks for m=1..16 completed:
    PASS prefix identities=304, positive core identities=16,
         exact rational tilt identities=840, conditional tails=7632
The prefix checks compared both w=1,2 against repeated literal jumps;
the core checks compared against the #86 recurrence. The tilt checks
used z=0,1/7,2/3,1,2. The tail tests used nonnegative rational ratio
sequences, including ratios zero or above one, both lo=0,1 and empty
events. An earlier larger diagnostic timed out and is not credited.

Concurrent #176 has a more extensive real-source path and multiscale
moment candidate. It was found on the pre-PR recheck. The overlapping
path identity is independent evidence, not new unique coverage;
prefer the verified version of one. The arbitrary-factor normalization,
direct normalized empty-event-aware tail, and modulus specialization
are the complementary deliverables here. No protected/pre-existing
file is modified. Local lean/lake/gh absent and direct git DNS failed;
the pinned local check was not run. Request Research CI, then integrate
the source-level lemma into the actual analytic estimates. Keep #175
and #1 open until their acceptance criteria are actually verified.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3359 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
therefore kernel-verified components, not merely candidates; the
remaining unproved obligations are the full certificate replay and
low-frequency signed curvature integration, not these modules.
