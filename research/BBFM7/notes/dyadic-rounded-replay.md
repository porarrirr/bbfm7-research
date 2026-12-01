# Fixed-grid transcendental replay (issue #220)

This is a stacked contribution on PR #224 (82127b0e7e02dec8f21661c69bcacac14ed5ad99). Its elementary Taylor/inverse-function inequalities are reused; no second implementation of those witnesses is submitted. The new module is `Swarm/Contributions/BBFM7DyadicRoundedReplay.lean`. This is an unverified Lean proof candidate, not an endpoint proof of BBFM7.

## Why rounding matters for the #160 certificates

Exact rational powering doubles denominator bit length at every squaring; carrying the full Taylor denominator through argument reduction makes a large mesh unnecessarily expensive. For integer precision p, put U=2^(-p), down(a)=floor(a/U)*U and up(a)=ceil(a/U)*U. The code proves down(a)<=a<=up(a), and both rounding displacements are < U.

For the exponential, start from #224's certified small-argument endpoints after reduction q/2^k. Clip the lower endpoint to zero and round each endpoint outward. Iterate [l,u] -> [max(0,down(l^2)),up(u^2)]. The lower endpoint is nonnegative by construction, so squaring is monotone and no reciprocal or nonzero hypothesis is needed in the recurrence. Every output endpoint has denominator dividing 2^p. Near underflow the lower bound can become zero; the log checker will then reject brackets rather than claim a false inequality.

For cosine and sine, retain centers c,s clipped to [-1,1] and a common nonnegative error e. Use #224's trig_double_step with exact real trigonometric functions. Since |c|<=1, the next unrounded centers 2c^2-1 and 2sc each have error <=4e. Clipping never increases the distance to a true value in [-1,1]. Downward rounding changes the center by <U. Set e'=up(4e+U), yielding e' <= 4e+2U. All three stored numbers have denominator dividing 2^p. Consequently
    e_k+U <= 4^k(e_0+U).
This inequality is included as a Lean theorem, trigLift_error, not merely used as a numerical estimate. The fixed precision is a parameter, not a restriction on the analytic theorem.

For example, with n=48 and p=160, the seed truncation radius for |q/2^k|<=1 is at most 2/48! < 2^(-200). Including rounding and clipping gives e_0 < 3U. For |q|<=4096 one may choose k<=12, giving e_k < 2^(-134). This is an absolute error guarantee, not a relative guarantee near a zero.

The rounded log check only accepts l,u if expRounded(l).upper<=x<=expRounded(u).lower for positive x. The proof uses the exact inverse relationship between real exp and log. It never trusts a floating-point value of log.

## Diagnostics

An independent Python Fraction implementation of the new endpoint-squaring and clipped shared-radius recurrences was exercised with p=160, n=48. It checked grid denominators and the geometric trigonometric error bound exactly, tested 46 exponential inputs and 168 sine/cosine evaluations against 100-decimal-digit mpmath references, and checked exact rational log bracket signs on 65 positive inputs (including powers of two down to 2^-90). All passed. The same test harness also checked 109 atan brackets and 50 sqrt brackets as diagnostics, but those are not new Lean obligations of this contribution. The reference values are diagnostics only, not trusted certificates or Lean kernel results.

## Verification status and next step

The local environment has no lean, lake, elan or gh; direct git clone fails DNS resolution. The mandated local command `python3 scripts/check_research.py --base origin/main` could not be run. The code must be checked by repository CI (including dependency #224), and no proof should be accepted merely because of the Python tests. Remaining: connect the grid evaluator to the actual #160 interval formula, certify the mesh inequalities by kernel computation, and discharge all analytic boundary and assembly obligations. No claim is made that the full mesh was replayed, that the conjecture is solved, or that the Lean source elaborates before CI verification.
