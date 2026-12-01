# Actual large-shift endpoint candidate (2026-12-01)

Refs #1, #228, #442, #507, #508, #511, #512, #518, #519, #521, #524,
#529. Claim 7313006236.

This branch starts from pinned #524 head cdb77d61046189c2d8bc6a990de67c38df45c748.
It ports the exact #529 scalar data, normalization and soundness modules;
the #521 reserve module at 17ece0397f9eec9c046eec8f47da2e12a590ae9a;
and #519 root-arc, Gaussian-cutoff, tail and integral modules from
1a998937f228a80dc8b3a708a77f3231f3144397. The source is the verified
#508 damping plus the actual #512/#518 moment and phase path.

New candidate `Swarm.BBFM7.ActualLargeShiftEndpoint.actual_large_shift_lc`
has only the requested hypotheses: m>=2048, 0<z<=1/3, mz>=49,
1<=k, (k:Real)=OuterEndpoints.largeShift m z.
The conclusion is the original numB(2*m) coefficient inequality.
The same cell j selected by the actual phase theorem is used for all
four deterministic costs, root reserve, middle-arc rate and scalar
margin. CapsMatch checks the original cell endpoints and witness, and
the directed scalar caps against the source-side aggregates.
The real normalization and lowComparison monotonicity then produce
the pointwise comparison, and the #479 source_lc_of_polar_scalar
theorem concludes the literal LC inequality. No final acceptance premise,
new axiom, independent stochastic model or additional physical split.

Observed build diagnostics and attempted fixes:
* #518 Research 46656480002/job 142674224476 **built**
  BBFM7BellmanExactIntegerReplay (9.2s), despite overall CI failure.
  Its narrower imports exposed ordinary proof errors instead of the
  interpreter memory exceptions seen in #517/#521.
* Repair the real CountCore reflexivity induction, and the two real
  min-row monotonicity goals and denominator cancellation in
  BellmanExactBreakpoints.
* #517/#521/#518 ExactPolarFactors failures involve explicit
  typeclass instance equality and identity-function power goals.
  Use convert with rfl for instance goals and explicit change/ring
  for pointwise and derivative algebra.
* #519 Research 46656486028/job 142674243226 passed the root-arc build
  frontier but exposed LiteralPolarTail errors. Repair exponent
  multiplication order, the rational bound normalization, the physical
  N exponent, the explicit interval-integral measure, and the rate
  identity. The downstream LiteralPolarIntegral remains unverified.

Verification boundary: all of the new endpoint and repairs are
candidates. Local Lean/Lake/gh unavailable; direct Git DNS failed.
The exact-head Research build and kernel/axiom audit must succeed;
the new theorem has not yet been checked. There may be downstream
diagnostics hidden by failed dependencies, including closed cap
checks. No claim that the entire large-shift domain or BBFM7 is solved.
Main at inspection 076a1cd75734ec8b7b2f9411fd373035d2ce6d27; all
files are additions relative to main. Keep #228 and #442 open.
