import Swarm.Contributions.BBFM7FiniteLCKernel
import Swarm.Contributions.BBFM7ResidualReduction

namespace Swarm.BBFM7TerminalReduction

/-- The remaining infinite-family hypothesis: residual log-concavity at every
even index from 98 onward. -/
def ResidualLCFrom98 : Prop :=
  ∀ m : ℕ, 49 ≤ m → BinaryResearch.CoeffLogConcave (BinaryResearch.residual (2 * m))

/-- Exact terminal reduction of the corrected binary log-concavity proposition.
This is definitionally the terminal `BBFM.RevisedConjecture7` type; the public
wrapper is separated so this module does not depend on the denominator-only
`BBFM.Results` import graph.  The finite initial segment is kernel-checked in
`BBFM7FiniteLCKernel`; the spike correction is removed by
`BBFM7ResidualReduction`. -/
theorem corrected_of_residualLCFrom98 (h : ResidualLCFrom98) :
    BinaryResearch.CorrectedBinaryLogConcavity := by
  intro n hn k hk
  rw [BinaryResearch.numB_even_part n]
  let m := n / 2
  by_cases hsmall : m ≤ 48
  · exact Swarm.BBFM7.FiniteLCKernel.even_through98 m (by omega) (by omega) k hk
  · exact Swarm.BBFM7Residual.numB_logconcave_of_residual_even m (by omega) (h m (by omega)) k hk

#print axioms corrected_of_residualLCFrom98

end Swarm.BBFM7TerminalReduction
