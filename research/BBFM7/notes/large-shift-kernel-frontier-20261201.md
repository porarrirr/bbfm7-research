# Large-shift kernel frontier repair

Refs #1, #228, #442, #507, #508, #511, #512. Parent: `59265e76e9d7875cb567167abebaea8e75f4cd96`.

## Reproducible failures

- #507 Research 46638556973: ExactIntegerReplay, interpreter memory exception, exit 134.
- #511 Research 46639613349: ExactIntegerReplay and BellmanSourceCountCore, same failure.
- #512 Research 46640379514: both memory failures plus ExactPolarFactors line 120 unused tactics, line 166 pointwise function power and id derivative goals, and line 198 unused variable.
- #508 Research 46638398501 succeeded. Its damping module is unchanged.
- #476 Research 46623763306 and #479 Research 46624503893 failed independently; this patch does not imply their verification.

## Changes

Both memory-failing files imported all of Mathlib. The #512 run built 8989 targets; the #476 targeted-import run built 3728. This is a plausible shared resource cause, not a confirmed diagnosis. Replace the root imports with bounded imports and add the specific Finset/real imports at the breakpoint consumer. No memory threshold increase.

Preserve all ten physical cells, rounded rows, slopes, base counts, and the original score. Independent BigInt arithmetic on the literal #512 row data checked 240 multiplication-only row guards and 82 eligible endpoint comparisons; 48 endpoints below base. Maximum eligible score numerator bit length 75. Separate the 60 row proofs and 130 endpoint proofs. For each eligible endpoint, first establish the exact closed totalNum identity by definitional equality, then prove the literal natural inequality. The generated numeral is not a trusted acceptance input: the original expression must reduce to it in Lean. No external result is assumed. No new cell or estimate.

The polar repair replaces the unnecessary derivative conversion tactic sequence and explicitly reduces the function-power application to pointwise real powers in the cubic derivative. The square-order proof does not need the first nonnegativity hypothesis; preserve its signature. All changes concern files absent from pinned main, not protected sources or verification code.

## Boundary

Local lean/lake/gh unavailable, direct GitHub DNS failed. Mandatory local verifier and independent kernel replay not run. Exact-head Research must establish whether the candidate repairs work. The actual moment and phase endpoints remain unverified. After these blockers, connect the existing deterministic variance/angular/reserve budgets to the same ten cells, prove the scalar guard, and apply #479's original-source integral endpoint. No claim of completed log-concavity or issue closure.
