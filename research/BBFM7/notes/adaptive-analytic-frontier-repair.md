# Adaptive small-tilt analytic frontier repair

Refs #1 (non-closing), #314, #410, #494, #509, #515, #520, #522, #523, #526.
Claim: https://github.com/porarrirr/bbfm7-research/issues/314#issuecomment-7313793550.

Pinned starting head: #526 `3b253a91df0e489d8c10d40ee4f629a85008da63`.
Research failure: https://github.com/porarrirr/bbfm7-research/actions/runs/46658182443/job/142680221406.
#515 exact head `3b4c00a853c4dc6a1a01431f430721f85793429d`,
job 142673617608, also fails at line 12 in all four replay bands with a
recursion-depth failure from the CBV attempt. #520 and corrected #522
had active runs 46656699333 and 46657410499 when inspected; do not cancel them.
#410 and #494 already passed Research and are unchanged.

## Repair scope

- Replace the expensive finite existential search in adaptive_cover by an
  explicit index computed from the sorted edges; still kernel-check the
  index bound and both endpoint inequalities for every original elementary
  closed cell. An independent integer-only diagnostic checked 128/128
  elementary cells in each of the four bands. The 105+84+61+55 edge
  partition and 9/500 guard are unchanged. No scalar margin is credited
  from this diagnostic.
- ClippedGeometricLaw: fix the unused likelihood-ratio bound binder; the
  bound follows from nonnegativity of r without that hypothesis.
- LiteralRowTransport: split expBox nonnegativity, make the underlying
  logistic formula and the rational-to-real casts explicit, replace
  anonymous cast metavariables by typed witnesses, and explicitly
  unfold the square before using mul_le_mul.
- SlabSourceBounds: use an explicit equality of Gaussian exponent
  scalings followed by the existing weighted variance inequality.
- DirectedDeficitArithmetic: simplify the k=0 branch of powLoop with
  if_pos; keep the rounded upper second-moment bound in an explicitly
  typed rational expression before transporting it to the real inequality.
- DirectedQuadratureSoundness: explicit rational/real cast transport,
  nonnegative upper endpoint, volume interval-integrability types, and
  even-power nonnegativity in the integral monotonicity arguments.
- All four adaptive replay bands use the original decide +kernel directly,
  avoiding the observed fatal CBV recursion rather than depending on a
  fallback that never runs. The smaller cover is not a measured runtime
  improvement; the full job may still exceed 45 minutes.

The evaluator, directed arithmetic, physical cell definitions, actual
integral and coefficient theorem statements are not altered. No new
assumptions or native shortcuts. All changes are additions relative to
main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Verification status and next command

Uncompiled static repair candidate only. Local lean, lake, elan, gh
are unavailable and direct git DNS resolution fails. Local checker and
kernel audit cannot be executed here. The new PR requests the unchanged
Research verification. Run

    python3 scripts/check_research.py --base origin/main

and inspect exact-head results for adaptive_cover,
all_adaptive_cells_accepted, actual_small_tilt_gap,
hlow_margin_small_tilt, actual_small_tilt_log_concavity,
and ActualCellRateSeam.actual_shift4_small_tilt_lc including their
axiom audits. The source-side chain can still expose later elaboration
or mathematical failures after these dependencies pass. Keep #314 and
#1 open. Do not merge or count the finite region until the full kernel
replay and audit are green. Do not repeat the large-N research.
