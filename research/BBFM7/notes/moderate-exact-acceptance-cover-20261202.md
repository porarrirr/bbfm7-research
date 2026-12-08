# Moderate exact acceptance and continuous-cover interface

Refs #1, #446, #454, #539, #559, #567, #570. Claim 7339844702.
Base `origin/main` `0edeca83954928d0ad37951259ca68bd465ff6e8`.

## Scope

This note records only the rational-cell acceptance layer and its continuous
cover for the moderate domain.  It does not assert signed-source curvature,
log-concavity, or any terminal BBFM7 result.  The low/high-arc analytic
assembly remains a separate dependency.

## Source provenance

The six evaluator/replay modules are byte-identical to the corresponding
files at #570 head `1ab00854c6dd160075c817046c09c557366401ec`:

| file | SHA256 |
| --- | --- |
| `Swarm/Contributions/BBFM7SingleGeometricLedger.lean` | `21ebbae24e05a290d6c964a8ad9e196d23f223b22bf894142f4737ca35abfede` |
| `Swarm/Contributions/BBFM7SingleGeometricBand0.lean` | `1242e4fb698beee1414a32601936173b7aab7093a4132745dbf2239ac72efc53` |
| `Swarm/Contributions/BBFM7SingleGeometricBand1.lean` | `b5d02c14c20d074d506b8c80d1b76447f77560640a97e83e9bc3dcb88980ac7b` |
| `Swarm/Contributions/BBFM7SingleGeometricBand2.lean` | `4935727608ab62778487d68c1a5c9b36a0b3867fc41ce7fe02e4ecd202dad60e` |
| `Swarm/Contributions/BBFM7SingleGeometricBand3.lean` | `b4a6aec981505294d024df57a19a71879a7e6b78f3ef596d39eaea05587c558e` |
| `Swarm/Contributions/BBFM7SingleGeometricLedgerCover.lean` | `575d1fdf7f8023705650bdc708393ec13dafb97f83b886b8e91ddcbca0c4b6fc` |

Research verification succeeded for that exact #570 head in run
[46823372188](https://github.com/porarrirr/bbfm7-research/actions/runs/46823372188).
The preceding exact-ledger/polar line also passed at #567 head
`e87dfad51b9e0f79a7ea6ce2b72dcd06c1f78f65`, run
[46823365510](https://github.com/porarrirr/bbfm7-research/actions/runs/46823365510).
No arithmetic semantics, cell endpoints, guards, row caps, `numB`, rounding,
or acceptance threshold were changed in this branch.

## Exact kernel diagnostic and repair

The one-band uncapped replay boundary is now explicit in Lean:
`Swarm.BBFM7.SingleGeometricLedger.uncapped_from_2048_first_cell_rejected`
proves both that `⟨0,128,39⟩` is the first original cell and that

```text
accept 2048 none ⟨0,128,39⟩ = false
```

by the ordinary kernel decision path.  Thus the finite capped lower row
bands are mathematically necessary for the acceptance semantics; they are
not an implementation fallback.  The uncapped geometric comparison is used
only in the final row band beginning at 6144.

While packaging this diagnostic, `decide` could not synthesize equality
decidability for the literal `Cell` head comparison because `Cell` does not
derive `DecidableEq`.  That was an elaboration failure in the new interface
only.  The static first-cell equality is now proved definitionally by `rfl`;
the arithmetic rejection remains a `decide +kernel` proof.  The evaluator and
cell semantics were not altered.  This matches the earlier repair history:
the visible #559 failure occurred after the four band modules had already
printed their standard axiom audits, and the preceding `accept_spec` issue
was an interface elaboration mismatch rather than an arithmetic cell
change; the current repaired line destructures the computed `marginData`
result before exposing the strict margin witness.

## Exported interface

`Swarm/Contributions/BBFM7ModerateAcceptance.lean` exports the following
facts in namespace `Swarm.BBFM7.SingleGeometricLedger`:

- `cells_length`: there are 115 original closed tilt cells.
- `exact_decision_count`: four row bands therefore give exactly 460 cell
  acceptance decisions.
- `uncapped_from_2048_first_cell_rejected`: the kernel boundary diagnostic
  above.
- `every_cell_accepted_in_four_bands`: every listed cell is accepted in each
  of the finite bands `[2048,2560]`, `[2560,4096]`, `[4096,6144]`, and the
  uncapped final band from 6144.
- `moderate_exact_acceptance`: for every natural `m ≥ 2048` and every real
  `z ∈ [1/3,8/9]`, there are a row band `(M,U)`, an original cell `c`
  containing `z` at its closed rational endpoints, a true acceptance decision,
  and a rational `marginData` witness strictly above `79/1000`.

The continuous tilt cover is exact endpoint coverage through the contiguous
closed cells.  It is not sampling, interpolation, or external arithmetic.
For finite `U = some N`, the interface includes `m ≤ N`; for the final
`U = none` case it includes `6144 ≤ m`.  The row-band lower bound always
satisfies `M ≤ m`.

## Local verification

The focused build command was

```sh
lake build Swarm.Contributions.BBFM7ModerateAcceptance
```

in this worktree.  Its successful output audited only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound` for the four band acceptance
theorems, `allAccepted`, `tilt_cell_cover`, `row_band_cover`, `accept_spec`,
`every_cell_accepted_in_four_bands`, and `moderate_exact_acceptance`.  The
counting theorems `cells_length` and `exact_decision_count` used no axioms;
the negative-boundary and acceptance/cover interface theorems used only the
same three standard axioms.

During local iteration, already-built artifacts for the six byte-identical
acceptance modules were copied from the independently CI-passing #570
checkout solely to avoid repeating hours of local arithmetic elaboration.
That copying is not itself source evidence.  The durable evidence must be
research verification of this branch's exact pushed head; CI, not the copied
artifact cache, is authoritative.

## Boundary

This branch deliberately stops before the signed analytic assembly.  In
particular it does not prove actual source moments, the signed integral,
moderate curvature, or log-concavity.  Its reusable contribution is the
kernel-checked scalar acceptance/cover interface needed by that separate
assembly, with a reproducible ordinary-kernel diagnostic showing why the
four-row capped schedule cannot be replaced by one uncapped band at 2048.
