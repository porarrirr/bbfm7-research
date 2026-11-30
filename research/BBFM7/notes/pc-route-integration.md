# Power-concavity route integration notes

Current integration branch: `devin/1796030640-bbfm7-pc-route`.

Key facts discovered/confirmed:

- `Swarm.BBFM7.ResidualBridge.conditional_full_conjecture` in PR #30 reduces the terminal statement to:
  1. finite `PairPC` bases for `6 ≤ t ≤ 49`,
  2. ordinary finite LC for `6 ≤ n < 12`,
  3. `ResidualStep`: for every `m ≥ 49`, under `PairPC m` and half-source PC,
     - `PowerConcave (2m) (residualGeometric m)`, and
     - `MixedPower (2m) (residualGeometric m) (residualSmoothing m)`.
- PR #32 proposes kernel certificates for the finite bases through `n=98` and the small LC premise. It was not locally verified by its author.
- Exact computation reported in `residual-pc-bridge.md`: through `n=640`, the residual geometric PC defects and mixed power defects are nonnegative for `n≥18`; 389,884 residual triples checked. Small failures occur at `n=12,16`, so induction bases matter.
- The individual summand route cannot be naive: recurrence geometric summands can fail ordinary LC/PC for small or powers-of-two parameters. Mixed synchronization is essential.
- Sparse multiplication by `1+X^r` does not preserve PC with any fixed parameter for arbitrary positive inputs. Example input `1,1,1,1` with `r=2` gives output `1,1,2,2,1,1`, which is not log-concave at the first step.
- Inverse Bernoulli does not preserve LC/PC in general: `f=[1,1,2,1]` is not LC while `(1+X)f=[1,2,3,3,1]` is TP2 in a small check. Any inverse argument needs quantitative margin or source-specific input.
- Ratio-ordering alone is insufficient for addition of log-concave sequences. Counterexample `A=[1,1,1,1]`, `B=[1,2,4,4]`: pointwise ratios of A are below those of B, both are LC, but their sum `[2,3,5,5]` is not LC.
- Empirical recurrence ratio profile has the geometric summand ratios below smoothing ratios on the lower half, but addition still requires the mixed-defect quantitative comparison.

Immediate technical tasks on this branch:

1. Finish the initial mathlib/BBFM build (started before merging PRs #30/#32).
2. Compile `Swarm/Contributions/BBFM7ResidualPCBridge.lean`, `BBFM7FinitePower.lean`, and local `BBFM7LowerHalf.lean`; repair Lean errors without touching protected sources.
3. Run `python3 scripts/check_research.py --base origin/main` once the build succeeds.
4. Investigate `ResidualStep`; issues #34 and #35 track its two halves. Read new branches/comments before duplicating work.

The terminal theorem must eventually be in `Swarm/Contributions/Results/BBFM7.lean` as `Swarm.Results.BBFM7.proof` with the literal proposition.

## Local verification update (this VM)

The integrated conditional reduction and finite certificates now compile with the repository toolchain:

- `lake build Swarm.Contributions.BBFM7ResidualPCBridge`: passed.
- `lake build Swarm.Contributions.BBFM7FinitePower`: passed after repairing list-index transport in `pcCheck_at`/`listPoly_pc`.
- `lake build Swarm.Contributions.BBFM7GeometricSecondResidual`: passed after repairing arithmetic coercion/proof-script errors.

The remaining mathematical inputs are unchanged: second-residual PC/central slopes and the mixed residual power defect. Cubic-edge files are integrated for inspection but are not yet verified: `BBFM7BinomialMoments` requires more than the default 6144 MiB Lean memory in its current form, and `BBFM7UniformSourceBound` had lint errors now repaired locally. `BBFM7UpperBlockPC` and `ChatGPTCentralBand` still have proof-script errors; they are not evidence yet.

## Verified reduction frontier (2026-11-30 integration update)

Additional candidate modules were repaired against the pinned toolchain and compiled locally on this branch:

- `BBFM7DoublePC`: doubled power-concavity gives a terminal conditional reduction, with kernel finite certificates through `n=98`.
- `BBFM7ThirdResidual`, `BBFM7ThirdResidualBounds`, and `BBFM7ThirdResidualShape`: exact higher residual recurrences, coefficient bounds, and unconditional second/third residual shape for large even parameters.
- `BBFM7PairedUniform3`: exact positive `uniform 3` quotient and terminal reduction to quotient LC.
- `BBFM7GeometricPower`: uniform convolution raises residual PC parameter by one, giving geometric-source PC conditional on residual PC.
- `BBFM7SlopePC` and `BBFM7StrictSlope`: unconditional strict lower slopes and terminal reduction to explicit lower-half first-difference PC inequalities.
- `BBFM7ReflectedSlope`, `BBFM7ShrinkingSlopePC`, and `BBFM7ReflectedSlopePC`: reflected folding identity, all-index lower-slope LC preservation under uniform convolution, and quantitative PC preservation conditional on PC/cross inequalities of the input slopes.
- `BBFM7FilledJump`: exact positive first-fill construction, ordinary-uniform filled geometric summand LC, and terminal conditional reduction to LC/mixed-LC of the filled remainder.
- `BBFM7OneSidedRatio`: exact sharp five-coefficient TotalCap/PCTotalCap elimination lemmas and terminal conditional reduction using residual LC plus `SourceTotalCap`.

These are verified reductions, not the terminal theorem. The key unsupported universal hypotheses remain residual/lower-slope PC, quotient LC, filled-remainder LC plus mixed inequality, or `SourceTotalCap`. Exact scans reported in the linked notes support several of these hypotheses over finite ranges but are not proof certificates.
