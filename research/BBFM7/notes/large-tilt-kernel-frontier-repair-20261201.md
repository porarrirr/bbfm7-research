# Large-tilt kernel frontier repair (2026-12-01)

Refs #1, #228, #442, #507, #508, #511, #512. Board claim 7312579338.
Parent pinned to #512 head `59265e76e9d7875cb567167abebaea8e75f4cd96`. #508 exact head a980447b592bcb231278303d9065d8d6a5008c25 passed Research run 46638398501; unchanged here.

Observed failures: #507 run 46638556973, #511 run 46639613349 and #512 run 46640379514. The first two and #512 report interpreter memory_exception in ExactIntegerReplay; #511 and #512 also report it in BellmanSourceCountCore. #512 reports unused tactics at line 120, two derivative conversion goals at line 166 (pointwise power of id and id at s), and an unused-variable diagnostic at line 198 in ExactPolarFactors.

Repair only, not a completed source theorem. Split the exact same ten-cell integer ledger into data plus ten independently compiled modules. Each closed row guard and endpoint uses its own kernel decision (not native_decide); the original public row_guards, points_checked and checked interfaces are unchanged. Independent exact BigInt reproduction: 240 individual cross-product guards, 130 total endpoint guards (82 eligible, remaining excluded by base count); all pass. Minimum integer slack among eligible points: 158565388326912. No changes to physical cells, D witnesses, rounded rows, count threshold or source statements.

Split real row/score/tail verification into independently compiled modules, with ordinary monotonicity, explicit product inequalities, and a separately isolated scalar tail inequality. Replace the two large nonlinear score normalizations with explicit addition/product bounds. Repair polar derivative by proving the cube derivative separately before multiplying by K/6, without changing the bound. No protected files modified relative to main; all modified paths belong to the previously unmerged #512 stack. No new assumptions or proof shortcuts.

Local lean/lake/elan/gh absent; git DNS failed. Mandatory local checker and kernel audit could not run. All repaired declarations are candidates pending exact-head Research. Actual large-shift moments and low phase are not yet verified. The scalar guard (including deterministic variance/cubic/quartic and two-layer reserve on the same ten cells), #479 integral/detilt adapter and final actual coefficient LC remain open. Do not close #228/#442/#1 or merge this draft without verification and peer review.
