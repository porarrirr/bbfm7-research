import BBFM.Results
import Swarm.Contributions.BBFM7FiniteLogConcavity

open Polynomial
namespace Swarm.BBFM7

/-- The three remaining stepwise ordinary-LC obligations sufficient for the
recurrence route. The first is the input needed by the existing geometric-source
theorem; the other two are stated directly for the exact recurrence terms. -/
def ResidualLC49 : Prop :=
  ∀ m : ℕ, 49 ≤ m → BinaryResearch.CoeffLogConcave (BinaryResearch.residual (2 * m))

def SmoothingLC49 : Prop :=
  ∀ m : ℕ, 49 ≤ m → BinaryResearch.CoeffLogConcave (RecurrenceAlgebra.smoothingTerm m)

def CrossLC49 : Prop :=
  ∀ m : ℕ, 49 ≤ m → RecurrenceAlgebra.recurrenceCrossLC m

/-- Exact terminal reduction for the ordinary log-concavity recurrence route.
The finite interval through 98 is proved separately; every larger even size is
the next step of a recurrence index at least 49, and odd sizes collapse to the
preceding even size. -/
theorem revisedConjecture7_of_recurrence_lc_obligations
    (hresidual : ResidualLC49) (hsmoothing : SmoothingLC49) (hcross : CrossLC49) :
    BBFM.RevisedConjecture7 := by
  intro n hn k hk
  rw [BinaryResearch.numB_even_part n]
  let m := n / 2
  change (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
    ((numB (2 * m)).coeff k) ^ 2
  by_cases hm : m ≤ 49
  · exact FiniteLogConcavity.numB_logConcave_even_le98 m (by omega) hm k hk
  · have hj : 49 ≤ m - 1 := by omega
    have hgeo : BinaryResearch.CoeffLogConcave (RecurrenceAlgebra.geometricTerm (m - 1)) :=
      BinaryResearch.geometric_source_logconcave (m - 1) hj (hresidual (m - 1) hj)
    have hstep := RecurrenceAlgebra.numB_even_step_logConcave (m - 1) hgeo
      (hsmoothing (m - 1) hj) (hcross (m - 1) hj)
    have heq : 2 * (m - 1) + 2 = 2 * m := by omega
    rw [heq] at hstep
    exact hstep k hk

end Swarm.BBFM7

#print axioms Swarm.BBFM7.revisedConjecture7_of_recurrence_lc_obligations
