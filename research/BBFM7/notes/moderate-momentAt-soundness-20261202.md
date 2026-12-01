# Literal moderate moment evaluator soundness (2026-12-02)

Refs #1 #446 #454 #510 #534 #537 #539 #541 #556 #559. Board claim 7317199089.
Independent replacement of #559 relative to its audited #556 base
59d9e63155c85d47106ed159d9c4d67d2596a94b. Do not merge both copies.
Main inspected at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
#556 Research run 46678373492 succeeded; #559 run 46680119616 failed.
#559 individually built all four Band modules, the Cover, LedgerRounding,
SingleGeometricMoments, and ModerateNormalizedSuffix; its TailPayment
and Transport failed with elaboration/positivity/lint diagnostics.
The new branch addresses those observed diagnostics and preserves the exact
ledger and 460 decisions. Downstream candidate modules still need CI.

## Mathematical proof of the evaluator bridge

Let h be the selected prefix depth (1 through 9), W_j the rational upper
row weight, mu_i and v_i the two upper momentBox columns. Set
c_i = sum_{j=i}^{h-1} W_j 2^{-(j-i)} and
I_h = sum_{j=0}^{h-1} W_j(1-2^{-j}).
The recursive slope is exactly c_i on the suffix starting at i.
Expanding the recurrence for meanUpper gives I_h + sum_i c_i mu_i:
each forced affine half-step contributes c_{i+1}/2, whose sum has
coefficient sum_{a=1}^j 2^{-a} = 1-2^{-j} at W_j.
Expanding varUpper gives sum_i c_i^2 v_i.
These are exactly the initial and final fields in the unmodified
momentAt fold. The Lean proof expands the existing nine possible
prefix lengths symbolically in arbitrary W_j and b_j; it does not add a
cell or check a sampled stochastic law.

An Option fold cannot recover after failure: the successful final state
therefore gives a successful momentBox at every visited index, and replacing
each successful box by its value reproduces the ordinary fold exactly.
No unproved box acceptance is supplied. The tail fold is the sum of the
remaining rows in both columns plus the original 10^-9 pad.

Use actual_full_payoffs on the same dependent joint law. For a finite
row band take the comparison cap floor(N/2^i); in the unbounded band use
the actual finite cap floor(m/2^i). The cap-independent geometric moment
bounds apply uniformly to every finite cap when rho<1. If rho=1 with
U=none the evaluator rejects that prefix; Option success precludes it.
This is not an independent actual-lag law or an infinite actual law.

Let delta=mu-S0, v=var, t=(tailL2,tailL1).
The normalized adverse first moment is bounded by
(sqrt(v+delta^2)+delta)/(2 sqrt(m))+t.2.
The normalized L2 norm is bounded by
sqrt(v+max(0,delta)^2)/sqrt(m)+t.1.
Since v>=0, sqrt(v+delta^2)+delta>=0 even for negative delta.
Use sqrt enclosure, su>=sqrt, 0<sl(M)<=sqrt(M)<=sqrt(m), and up>=identity;
the denominator direction is justified by numerator nonnegativity. The
L2 norm is nonnegative before squaring, and its square equals the
literal second moment divided by m. Thus momentAt success implies the
two returned columns bound the actual moments.

Each filterMap member comes from a successful prefix. Both moments are
bounded by every such pair, so taking independent componentwise minima
preserves both inequalities even if different prefix lengths attain the
two minima. Accept=true forces marginData success, which in turn forces
momentBudget success. The existing allAccepted, tilt_cell_cover and
row_band_cover therefore suffice for the full real tilt interval and all
m>=2048, including m>=6144. No additional moment/independence hypothesis
is required in the candidate endpoint.

## Lean candidates

- ModerateMomentFold.preFold_state, momentAt_state, tailFold_state
- ModerateMomentSound.directed_rounding, momentAt_sound, momentBudget_sound
- ModerateMomentCells.actual_moderate_moment_budget

Independent core Lean 4.36.0 queue 2968b16f-62c5-4ac8-b732-a9dcffca676f
verified Option fold success extraction and exact replacement (standard
axioms only). Queue 7a57468c-7d8a-42b1-9fd0-a680242e8da5 verified fixed
nine-row list lookup/drop/fold reduction; 85f9446b-7b80-4001-855c-e876131a03ed
verified tuple bind definitional equality; 7775b156-6fe4-4a03-9fe5-7c5e467c7e92
verified nested Option failure propagation. The repository's Mathlib and
Lean 4.34.0-rc2 toolchain are not available locally or in that queue.
Local Lean/Lake/gh absent; direct git failed DNS, mandatory local checker
could not be run. Actual module candidates require exact-head Research CI
and axiom audit; do not claim kernel-verified moment soundness before it
succeeds. Remaining beyond this scope: signed phase/damping/integral and
saddle seam; root and both issues remain open. Do not merge on paper proof
or the independent core queue alone.
