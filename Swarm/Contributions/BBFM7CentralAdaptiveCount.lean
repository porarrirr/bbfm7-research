import Swarm.Contributions.BBFM7CentralAdaptiveAssembly

open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand
open Swarm.BBFM7.CentralAdaptiveAssembly

namespace Swarm.BBFM7.CentralAdaptiveCount

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Counts coefficient-envelope calls, not individual signed inequalities. -/
def originalGuards : ℕ :=
  (allRows.map (fun xs => 33 * xs.length)).sum

def adaptiveGuards : ℕ :=
  (allRows.map (fun xs => (xs.map (fun w => cutoffFor w.B + 1)).sum)).sum

theorem originalGuards_eq : originalGuards = 213477 := by decide +kernel
theorem adaptiveGuards_eq : adaptiveGuards = 133927 := by decide +kernel

theorem removedGuards_eq : originalGuards - adaptiveGuards = 79550 := by
  rw [originalGuards_eq, adaptiveGuards_eq]
  decide

theorem adaptive_of_original (M : ℕ) (w : Witness)
    (h : WitnessReplay M w) : AdaptiveWitnessReplay M w := by
  intro d
  have hd := d.isLt
  have hc := cutoffFor_le w.B
  let i : Fin 33 := ⟨32-d.val, by omega⟩
  have hi : 32-i.val = d.val := by dsimp [i]; omega
  have hh := h i
  rw [hi] at hh
  exact hh

#print axioms adaptive_of_original
#print axioms removedGuards_eq

end Swarm.BBFM7.CentralAdaptiveCount
