import Swarm.Contributions.BBFM7PositiveCoreMargin
import Swarm.Contributions.BBFM7Reduction
import Swarm.Contributions.BBFM7DoublePC

/-!
# Terminal reduction to positive-core margin

Unlike the mixed-slope route, this reduction uses the exact positive
decomposition of the source.  If every sufficiently large positive core has a
relative Turan margin small enough to be absorbed by the binary-partition
count, then the original conjecture follows.  The finite base is already
kernel-verified through `n=98`.
-/

open Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.PositiveCoreTerminal

/-- The remaining positive-core obstruction.  The margin factor may depend on
`m`; only absorbability by the exact partition count is required. -/
def PositiveCoreMarginObstruction : Prop :=
  ∀ m : ℕ, 50 ≤ m → ∃ M : ℤ,
    1 ≤ M ∧ 8 * M ≤ b (2 * m) ∧ Margin M (intCoeff (core m))

theorem correctedBinaryLogConcavity_of_positiveCoreMargin
    (hcore : PositiveCoreMarginObstruction) :
    CorrectedBinaryLogConcavity := by
  apply Swarm.BBFM7.evenParametersSuffice
  intro m hm k hk
  by_cases hsmall : m ≤ 49
  · exact Swarm.BBFM7DoublePC.numB_logConcave_le99 (2*m) (by omega) (by omega) k hk
  · obtain ⟨M, hM, hb, hmargin⟩ := hcore m (by omega)
    exact Swarm.BBFM7.PositiveCore.source_lc_of_core_margin m (by omega) M hM hb hmargin k hk

#print axioms correctedBinaryLogConcavity_of_positiveCoreMargin

end Swarm.BBFM7.PositiveCoreTerminal
