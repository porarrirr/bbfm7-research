# Small-tilt literal replay: exact-head CI repair

Refs #1, #314, #410, #422, #440, #438 (issue). Claim 7309466166.

## Reuse and scope

Stacked on #440 head `9e9c4b95944b9e704f60911b3e71adef6b901b3e`. The requested missing strip is `0 < lam <= 1/8`, `128 <= m*lam < 100000` with the literal shift-four saddle. The existing #440 endpoint actually covers all `m*lam >= 128`, including the last band `(400, none)`. Do not drop that band: it is needed for the finite strip above 400 even when #410 supplies the unbounded endpoint.

#410 exact head `ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6` has successful Research runs 46587606637 and 46608039804. It is not re-proved here.

## Reproducible obstacle and repair

#440 Research run 46605994032, job 142498794992, failed before the endpoint and kernel replay. The logged direct failures were:
* `BBFM7DirectedScalarReplay.lean:148,150`: reserved token `omit`; subsequent unknown `damp` errors. Rename the binder to `omitted` in the evaluator and in the dependent `damp_positive_grid` theorem in `BBFM7DirectedQuadratureSoundness`. This is alpha-renaming only, not a change to the executable checker.
* `BBFM7DirectedScalarReplay.lean:322`: `norm_num` rewrites the upper exponential inequality before the subsequent `exact`. Prove the explicit real inequality from the cast of `0 <= x` and `Real.exp_le_one_iff`, then cast-normalize the pair.
* `BBFM7LiteralHighTail128.lean:583`: unnecessary sequencing lint. Replace the flagged `<;>` with sequential tactics.
* Existing static audit on #440 identified the inaccessible private lemma `LiteralHighTail128.variance_pos` called by the endpoint. Derive positivity from the verified public `OuterReferenceMoments.variance_small_lower_eighth` and `128 <= m*lam`.

The original 128 pivot cells times four count bands, exact rational operations, expBox evaluator, 9/500 acceptance test, soundness statements, and source LC endpoint are unchanged. The changes do not add axioms, placeholder proofs, native decisions, or assumed curvature. There is no new mathematical margin claim: the necessary next step is compilation of the existing analytic and arithmetic chain.

## Verification and remaining obligations

The local environment has no lean, lake, elan, or gh; git ls-remote and curl to GitHub/Lean releases fail DNS. No local build, check_research.py, kernel replay, or axiom audit was performed. The board claim was posted via the connector with the board format instead of running board.py. GitHub comparison with main `076a1cd75734ec8b7b2f9411fd373035d2ce6d27` showed only additions before this note, with four repaired paths relative to #440. All edits are to files not present on main.

The next actionable command on this branch is:

```sh
lake build Swarm.Contributions.BBFM7ActualCellMargin
python3 scripts/check_research.py --base origin/main
```

Inspect `all_cells_accepted`, `actual_small_tilt_gap`, `hlow_margin_small_tilt`, and `actual_small_tilt_log_concavity` for accepted axiom dependencies after the exact-head Research check. Additional elaboration errors or excessive kernel evaluation may remain. In particular the three actual integral payments and the 512 closed decisions are not yet known to pass. Do not merge or close #314/#1 until the full chain has actually passed and has been reviewed. Once verified, the literal endpoint can supply the shift-four small-tilt source premise of issue #438 without any additional margin hypothesis.

This branch is a compilation repair candidate and not a proof of the missing strip.
