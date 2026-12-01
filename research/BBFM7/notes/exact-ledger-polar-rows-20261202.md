# Moderate actual polar budgets (2026-12-02)

Refs #446, #454, #541, #556, #562, #563; PR #567.
Independent additive branch `agent/bbfm7-exact-ledger-polar-rows-20261202`, stacked on #563 head cbb887ef6d915a6cb08906929c4bd8aea0e0b825 (which includes the audited #556 decay). Board claim 7329810533 initially named another branch; this distinct branch avoids a concurrent collision. No integration or protected-file changes.

## New mathematical result

For any accepted cell, any real z in its closed interval with 0<z<=8/9, and every 0<=theta<=a, the actual supported carry path at any depth 9+n satisfies the literal phase-cost bound
`bitSum (fun b => phaseCost b.1 (b.2*theta)) (actualBits (9+n) m z lag) <= m * J * theta^3 / 6`.
The zero-lag reference satisfies the literal amplitude-cost bound
`bitSum (fun b => amplitudeCost b.1 (b.2*theta)) (actualBits (9+n) m z (fun _ => 0)) <= m * Qref * theta^4`.
Qref and J are precisely the sums of the original outward-rounded rational rows plus the existing pad. The local phaseCost_eq/amplitudeCost_eq identify the formulas with #478/#542, without importing their unverified factor modules.

For each retained row, p=z^w/(1+z^w), q=z^(2w)/(1+z^(2w)), w=2^i, and the true factor multiplicities are 2*(floor(m/w)-lag_i), lag_i. Interval monotonicity and denominator lower bounds give the directed Q/J row rates. The combined cubic cost is bounded by the capacity times max(2*cubic(p),8*cubic(q)); the factor of w and capacity multiply to at most m. This is a pointwise inequality on every supported actual path, not an independent-path law or a bound only in expectation.

For omitted row i=9+j, use the audited #556 depth_nine_decay and the #562 high-rate argument: w*t <= (512/10^25)*(1/4)^j and w^2*t <= (262144/10^25)*(1/2)^j, t=z^w. The angular denominator is >=1/2 for both p and q at every angle. Both normalized rates are <=16*w^2*t. Summing the geometric envelope gives <=8388608/10^25 < 10^-12, so the original pad suffices for every finite suffix with no upper m cutoff. This is plugged directly into the actual bit-list aggregation, not a proxy random variable.

The new accepted_polar_guards theorem extracts rowGood and both denominator positivity guards from accept M U c=true by unfolding the actual marginData. The list fold sumQ is identified with the exact finite sums. Thus no extra analytic hypotheses are imposed on an accepted cell. Applying the existing 460-cell cover/acceptance theorem to pick a cell is a separate dependency (not reverified in this PR).

## Evidence

Files:
- Swarm/Contributions/BBFM7ModerateLedgerPolarRows.lean
- Swarm/Contributions/BBFM7ModerateLiteralPolarBudget.lean

Final Lean source commit d4929a6c5e7565b0ed835f512e93aa6d747ede53.
Lean Compile Queue batch 79c71c9f-b782-406d-bd7b-d86e6f27bc36, exit 0, no warnings, no errors, no truncated diagnostics. The standalone program contains the original full SingleGeometricLedger source, verbatim relevant source declarations/proofs (actualBits, CapOK, actual_bitSum, levelTilt_pow, depth_nine_decay, finite_decay_sum) and both new modules' bodies. All printed axioms are [propext, Classical.choice, Quot.sound]. Earlier full-budget batch 542169da-d179-4a0a-99ff-ca3910b1cafb and accepted-budget batch 24c9fbf8-462e-4542-ba51-6e8dc329c3e8 also succeeded. This verifies the mathematical code in a standalone Mathlib environment, not the full pinned repository build or 460 cell replay. Local lean/lake/gh absent; git ls-remote failed DNS; scripts/check_research.py --base origin/main could not run locally. Require exact-head Research CI and audit before merge. At inspection #556 passed, #542/#559/#562/#563 had failed Research checks.

## Remaining signed-curvature goal

Use accepted_literal_full_budget alongside the same selected cell from #563 actual_moderate_moment_budget. Use phaseCost_eq/amplitudeCost_eq to rewrite literal costs in #542's actual_source_signed_deterministic. Discharge exact directed reference variance, deterministic all-path damping and exterior slab/volume bounds; use #566 sign-safe low-arc Gaussian integration and round each payment against the actual marginData. Verify allAccepted and all involved source theorems in exact-head CI. Then apply the #562 literal saddle and detilt endpoint. Neither the signed integral nor moderate LC nor BBFM.RevisedConjecture7 is claimed proved here. Keep all issues open.
