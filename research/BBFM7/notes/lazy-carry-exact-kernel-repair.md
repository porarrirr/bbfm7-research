# Exact leaf-check repair of the full lazy-carry attempt

Refs #1, #166, #294, #377, #389, #392, #394. Base of this independent
attempt is #394 head `e1d2751dc32df7273699de9b43c04a2ed443d453`,
with main `076a1cd75734ec8b7b2f9411fd373035d2ce6d27`.

## Reproduced CI diagnostics

- [#394 Research 46637667610](https://github.com/porarrirr/bbfm7-research/actions/runs/46637667610/job/142608343266):
  the carry recurrence, source invariant and replay soundness modules
  build. `BBFM7LazyCarrySplit.lean:40:41` leaves precisely
  `(true && true) = true` in `join_range_checked`. Close with reflexivity.
  It has not yet reached the split numerical decisions.
- [#392 Research 46638095485](https://github.com/porarrirr/bbfm7-research/actions/runs/46638095485/job/142609805800):
  the compact checkpoint pilot stops at `BBFM7CompactPackedState64.lean:26:2`,
  `(kernel) excessive memory consumption detected` during `segment48`.
  This is a separate actual resource failure, not a false certificate.

## Repair and optimization

The original leaf's `triple` evaluates a 14-step shift search repeatedly
before the directed mantissa test, with an exact multiplication fallback.
Its Boolean result equals the direct exact comparison: on success of
`quickCheck`, the existing `quickCheck_sound` gives the inequality;
otherwise the old definition is already the exact comparison. Structural
induction lifts the Boolean equality through the tree, row checker and
state replay. The proposed `rangeCertificate_eq_exact` thus replaces
computation but not the proposition. Exact multiplication may cost more
per arithmetic operation; the objective is fewer kernel reduction nodes,
not a claim of observed speed or memory reduction.

All sixteen original range acceptance statements (including the sixteen
eight-row subdecisions of the first range) are retained, with their
original parameters. The final `source_through4095` and
`rangeCertificate_sound` are byte-identical to #394. Existing radix
mass guards, two-digit halos, source linkage and parity reduction remain.
The 31 closed decisions rewrite via the equality before ordinary kernel
decision. No external acceptance data or changed target.

## Verification boundary

No new external coefficient scan: earlier scans already cover this
range. Local Lean, Lake, elan and gh were not installed and git and
installer DNS failed; cannot run the mandatory local verifier or board
CLI. The connector-equivalent claim was posted on #166. The new equality
proofs and all numerical acceptances are pending Research CI and peer
review; the split fix alone is not evidence of finite coverage. Higher
ranges still regenerate their prefixes, which may hit resource limits
even with the simpler leaf. Keep #166 and #1 open. Do not report the
full source theorem as established unless the complete kernel build and
audit pass.
