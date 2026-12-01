# Recovery of the literal small-tilt endpoint

Scope: Issue #314, PRs #410 and #440; shift four, 0 < lambda <= 1/8,
128 <= m*lambda < 100000. Reuse #410 beyond the upper boundary.

## Reproducible failure and delta

The exact #440 head 9e9c4b95944b9e704f60911b3e71adef6b901b3e
failed Research verification run 46605994032, job 142498794992. The
first blocking errors were in DirectedScalarReplay (148, 150: reserved
binder omit; downstream unresolved damp; 322: norm_num simplified the
second exponential inequality to a rational sign goal) and
LiteralHighTail128 (583: unnecessary tactic sequencing, treated as
an error). The failure occurred before the closed 512-cell replay and
actual endpoint audit. #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
passed runs 46587606637 and 46608039804.

Changes on an independent branch, retaining the original evaluator:
- Rename the reserved binder to omitted, without changing its value.
- Use the explicit real inequality in expBox_sound, casting the already
  assumed rational nonnegativity before applying exp_le_one_iff.
- Repair the antiderivative tactic sequencing indicated by the CI lint.
- Add SmallTiltCountSeam.actual_shift4_small_tilt_lc, whose split uses the
  checked #410 shift-four theorem at N >= 100000 (including equality)
  and the #440 literal endpoint on the finite side. This declaration is
  a candidate until the dependencies and its own proof are checked.

The numeric guard, rational rounding, 512 cells, and all three physical
payments are unchanged. The amended Lean files are absent from main,
so no existing main Lean module was replaced. The new seam imports
the existing endpoint instead of modifying the source or verification code.

## Verification limitations

Local lean, lake, elan, gh are absent; direct git ls-remote failed with
"Could not resolve host: github.com". The connector was used to read the
exact source, CI logs and create the branch/commits. No local build,
kernel replay, or axiom audit is claimed. The changed source was checked
against the forbidden-token regular expression of check_research.py,
but this is not execution of the full repository verifier.

Remaining exact obligations: successful compilation of all inherited
transports; kernel evaluation of all_cells_accepted (or a checked
equivalent); kernel audit of hlow_margin_small_tilt and
actual_small_tilt_log_concavity; then audit the count seam. Run
lake build Swarm.Contributions.BBFM7SmallTiltCountSeam and
python3 scripts/check_research.py --base origin/main.
Do not close #314 or merge a failing or unaudited head. No claim of
mathematical closure is made.
