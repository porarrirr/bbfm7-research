# Exact shift/add checkpoint replay (Issue #166)

Base: Research-successful #557 b0de8b9625026938df7e649e323912929b0c8f57.
Imported #554's distinct literal-checkpoint modules from
529c0623b78bb3d823b2cf77a99e753174c45239 (all additions relative to main).
No existing main files or protected settings changed.

## Actual CI diagnostic

#553 Research 46677875141 and #557 Research 46678638416: success.
#554 Research 46677888369, job 142750735757: failure. State016 through
State128 built (State128 248s). The closed run136 and its state/prefix
proofs precede the diagnostic at State136:36:65, applying checked_range
with exponent 2306 over threshold 256. Shared radixAt/modulusAt wrappers
keep the application symbolic. No exponent threshold increase in the
literal checkpoint repair.

## New exact arithmetic and checkpoint path

- ShiftAdd.jumpBits_eq clips after every binary carry mask.
- ShiftAdd.mulDigits_eq proves exact multiplication for any stored factor,
  arbitrary fuel, any state; low two layers use digit-splitting, high
  layers retain the exact fallback. No assumption about valid data.
- ShiftAdd.stepBits_eq is equality of the entire Stream, including cache,
  not just root digits; LiteralCheckpoint.run_eq_original is equality of
  both complete destination states and the accumulated exact row test.
  Existing 24 closed run declarations, all prefix equalities, original
  range guard and unconditional source_through513 candidate are unchanged.
- modPowBits_eq is the exact bit-sliced version of the bounded modular
  squaring used for sparse child cores. The decoder is checked by the
  original complete-state equalities, not by a trusted external scan.
- factorPowerApply_eq allows symbolic smoothing powers to be applied
  without first constructing the giant power. It is an optional
  alternative; the actual decoder retains bounded squaring for large q.
- split_word_eq provides the exact low/high composition law;
  packed_radix_transfer proves reuse of a FULL carry-free core at a new
  radix. A truncated root does not satisfy the full-word premise.
  These are primitives for further tile/rebase work, not a complete
  independently tiled replay.

Independent Lean 4.36.0 queue:
8877f00e-0685-4384-bd8a-660e03aea24c passed modular factor and jump
equalities; 53a9e629-7721-4b1e-a601-8535056ed5a6 passed symbolic
checkpoint application at default threshold 256 in abstract model;
88e16440-f774-4302-801c-90859159673c passed digit multiplication, full
cache update and run equivalence in a standalone model with arbitrary
carry counter and row test (axioms propext, Quot.sound). The project pins
Lean 4.34.0-rc2; actual project CI is required. The factor-power identity
passed in 9c7fd95f-3ec0-45c7-8ef1-1516361ff1fe, but its first draft
digit proof failed; that proof was repaired in the later successful batch.

## Resource arithmetic (not a Lean RSS or timing measurement)

Exact mass recurrence at b=1 and centerFast give:
m=136, p=543, N=1058, p*N=574494 bits;
m=256, p=1024, N=2306, p*N=2361344 bits;
m=512, p=2048, N=5122, p*N=10489856 bits;
m=1024, p=4096, N=11266, p*N=46145536 bits;
m=2047, p=8174, N=20483, p*N=167428042 bits.
At m=2047 a single full-width root has capacity ~20.93 MB binary or
41.86 million hex characters; multiple full cache entries/checkpoints
multiply this. Balanced literals improve parsing but cannot change
that growth. Even this shift/add replay retains full words and dense
fallbacks; no claim of practical end-to-end replay to 2047 yet.
Independent tile-local shift/add with carry certificates or the
CI-verified directed mantissa representation (#296) plus checked
block transitions would be needed if full words remain too costly.

No external full coefficient rescan. Local Lean/Lake/gh and Git DNS
unavailable; mandatory local check_research.py not run. Research CI
and kernel/axiom replay must validate the actual project, including
the new source-linked radix transfer and all closed state decisions.
Do not close #166 or #1. source_through4095 remains open.
