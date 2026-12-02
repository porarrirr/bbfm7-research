# Single-geometric moderate repair and literal mean-loss transport

Refs #1, #446, #454, #510. Claim 7312885862.
Audited base: #410 `ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6`.
Parent candidate #510: `e973bcda93148f2fdf5df00cc94840c7969cc2bb`.
Its exact Research run 46638653776, job 142611730097, failed with six
errors in SingleGeometricMoments (lines 45, 193, 205, 277, 292, 413).
The repairs are:
- unfold capVar before the nested capMean and capSecond;
- simplify the True disjunction left by normalization of geometric
  mean/second-moment recursions;
- use explicit ordered addition arguments in the three inequality proofs.

Repair commit ae4609e616d8d35d59cfb635860e9ed2d0e8cd0e.
Budget transport commit 72d284be402bf8274c2d5cc94577da8e1a0a4ba7.
Literal prefix/suffix transport commit 105977abb12bc5f5916cb0a2c93d7f450a0170c5.

## New source transport

For the comparison law at level i, the cap is levelRow i U. A recursive
outward budget replaces each capped mean and variance by a deterministic
upper bound. Nonnegative slopes make the comparison mean monotone in
these upper bounds; squared slopes do the same for the comparison
variance. This is not a claim that variance is monotone under stochastic
domination. The finite band handles r=1 without division; the unbounded
band uses the ratio estimates for the selected prefix, with U=m.

The actual meanLoss is precisely lagPay with the weights
2*2^i*(p(x)-p(x^2)), x=levelTilt i z, p(x)=x/(1+x).
On any real cell lo<=z<=hi<=1, the level tilts are ordered, rho is
antitone, and the weight is bounded by the minimum of the two envelopes
used in #510's existing directed ledger. These statements apply to
continuous z, not just endpoint samples.

The conditional recursion preserves the *whole prefix payoff*
(joint_prefix_payoff), so first/second adverse positive parts of the
actual meanLoss prefix can be compared using the finite geometric
budget. The omitted levels are not replaced by independent variables:
actual_suffix_first gives their exact marginal sum, actual_suffix_L2
uses the audited joint Minkowski inequality. The full adverse first
and L2 payments are bounded by prefix plus suffix. Finally, for
D,s>=0, (D*(D-2s))_+ <= (D-s)_+^2, with zero payment for favorable
shifts D<=s; actual_adverse_phase_payment transfers this to the source.
This is the needed source-level moment seam, prior to the actual
signed Fourier analytic bound.

## Remaining work and verification

No new exact 460-cell replay was executed here. #510's reported external
margin >79/1000 is evidence, not a kernel acceptance certificate.
The new Lean proofs are candidates pending exact-head Research CI.
Local lean/lake/elan/gh unavailable and direct GitHub DNS fails;
mandatory local check_research.py cannot run. Connector used for claim,
branch, commits, PR and CI evidence. All Lean modules are additions
relative to the audited #410 base; no existing main or base files or
protected sources changed. The #510 repair supersedes its failing
candidate without modifying its original branch.

Remaining: exact-head compilation and audit; rational rounding and
normalized suffix caps, #498 amplitude and #500 angular reserve
verification, continuous signed low/high arc integration and 460-cell
kernel replay, refMean/moderateShift equality, and final source
log-concavity. Do not close #454/#446/#1 or infer a terminal result.
