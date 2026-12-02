# Actual concrete central-band assembly

Refs #1, #178, #252, #312, #321, #345, #361, #362, #363.
Claim 7301170117. This branch is stacked on #362 head
312d5ac0de473e29e0a004e8f0a65203c4387c68, which contains all 6469 actual
accepted witnesses and the CI-successful #345 ancestor da05c19.
It includes unchanged source/checker dependencies from #252, #312 and #321.
No protected or existing base-branch file is changed.

## What the new modules connect

* CentralSourceEnvelope.referenceCheck_sound: the literal homogeneous
  integer checker of #252/#312 implies the exact real unnormalized
  second-difference field in CoarseEnvelope; the common 4096^D factor
  cancels. No external coefficient array or normalization premise.
* CentralConcreteAssembly.toEnvelope: the stored rational witness
  parameters, rational square-root upper witness, 33 mode inequalities
  and accepted source comparisons produce CoarseEnvelope.ofOldSlack.
* CentralConcreteAssembly.actual_band_of_replay: constructs a total
  clamped chain, chooses positive real W-th roots of the rational tilts,
  proves overlap and both endpoints from rational data (including the
  stronger #321 final power condition), and applies #345's
  actual_central_band_turan. No real root, exp or sqrt is evaluated by
  the certificate search.
* CentralConcreteBand: all 256 stored rows, independent closed rational
  geometry decision candidates, the global replay Boolean, the dyadic
  cut existence for all m>=512, invariance under complete mean depth,
  and actual_central_band_concrete / actual_numB_central_lc_concrete.
  The latter have only the global finite acceptance equality
  fullReplay = true as their remaining certificate premise.

## Independent arithmetic check of the *Lean data*

Parsed all sixteen #362 BBFM7CentralWitnessNNN.lean modules at the pinned
commit. Independently recomputed every bound using BigInt cross products
and exact rational arithmetic, including the square-root upper witness,
mode shifts, initial center, final power and final rational mean.
Result: 256 rows, 6469 accepted tilts, 213477 mode inequalities,
6213 adjacent overlaps, minimum integer overlap slack 412, zero failures.
The concrete CSV in #361 also passes all 256 stronger power checks.
These are independent external checks of the actual stored data, not
a claim of Lean kernel acceptance.

## Verification boundary

Local Lean/Lake/gh are unavailable and Git DNS has failed in this
environment. The new modules and the 256 rational geometry proofs are
candidates pending pinned Research CI. In particular, fullReplay=true
is NOT proved. The exact reference checker is a specification with
an expensive recursive packed source evaluation; it is not a practical
implementation for the full data set. The next task is to prove the
same acceptance contract via the shared packed normalized recurrence
(#363) or a checked directed interval recurrence (#361), then replay
in chunks. No external result is assumed as a theorem. Do not close
#178/#1 or merge before the current-head build, kernel replay and audit.

The exact full reference checker equality is sufficient but need not
be evaluated naively. A more efficient checker can prove its semantic
envelope output, which is the only use of the reference Boolean in
toEnvelope. This is the last finite input to the central theorem;
outer/shoulder/edge and finite original rows remain separate.
