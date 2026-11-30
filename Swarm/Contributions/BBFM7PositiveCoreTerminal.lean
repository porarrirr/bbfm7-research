import Swarm.Contributions.BBFM7PositiveCoreMargin
import Swarm.Contributions.BBFM7Reduction

/-!
# Terminal reduction to positive-core margin

Unlike the mixed-slope route, this reduction uses the exact positive
decomposition of the source.  A finite even-parameter base followed by an
absorbable relative Turan margin of the positive core proves the original
conjecture.  The threshold is explicitly flexible: exact computation rules out
starting the uniform-margin hypothesis immediately at `m=50`.
-/

open Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.PositiveCoreTerminal

/-- Remaining positive-core obstruction, with the finite/tail split explicit.
The margin factor may depend on `m`; only absorbability by the exact partition
count is required. -/
def PositiveCoreMarginObstruction : Prop :=
  ∃ N : ℕ,
    (∀ m : ℕ, 3 ≤ m → m ≤ N → CoeffLogConcave (numB (2*m))) ∧
    (∀ m : ℕ, N < m → ∃ M : ℤ,
      1 ≤ M ∧ 8 * M ≤ b (2 * m) ∧ Margin M (intCoeff (core m)))

theorem correctedBinaryLogConcavity_of_positiveCoreMargin
    (hcore : PositiveCoreMarginObstruction) :
    CorrectedBinaryLogConcavity := by
  obtain ⟨N, hbase, htail⟩ := hcore
  apply Swarm.BBFM7.evenParametersSuffice
  intro m hm k hk
  by_cases hsmall : m ≤ N
  · exact hbase m hm hsmall k hk
  · obtain ⟨M, hM, hb, hmargin⟩ := htail m (by omega)
    exact Swarm.BBFM7.PositiveCore.source_lc_of_core_margin m (by omega) M hM hb hmargin k hk

#print axioms correctedBinaryLogConcavity_of_positiveCoreMargin

end Swarm.BBFM7.PositiveCoreTerminal
