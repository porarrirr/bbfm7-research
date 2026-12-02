import Swarm.Contributions.BBFM7BellmanExactIntegerCell0
import Swarm.Contributions.BBFM7BellmanExactIntegerCell1
import Swarm.Contributions.BBFM7BellmanExactIntegerCell2
import Swarm.Contributions.BBFM7BellmanExactIntegerCell3
import Swarm.Contributions.BBFM7BellmanExactIntegerCell4
import Swarm.Contributions.BBFM7BellmanExactIntegerCell5
import Swarm.Contributions.BBFM7BellmanExactIntegerCell6
import Swarm.Contributions.BBFM7BellmanExactIntegerCell7
import Swarm.Contributions.BBFM7BellmanExactIntegerCell8
import Swarm.Contributions.BBFM7BellmanExactIntegerCell9

namespace Swarm.BBFM7.BellmanExactBreakpoints

theorem row_guards (j : ℕ) (hj : j<10) :
    List.Forall₂ (RowOK (right j)) [1,2,4,8,16,32] (rows j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Cell0.row_guards
  · exact Cell1.row_guards
  · exact Cell2.row_guards
  · exact Cell3.row_guards
  · exact Cell4.row_guards
  · exact Cell5.row_guards
  · exact Cell6.row_guards
  · exact Cell7.row_guards
  · exact Cell8.row_guards
  · exact Cell9.row_guards

theorem points_checked (j : ℕ) (hj : j<10) (x : ℕ × ℕ) (hx : x∈endpoints j) :
    0<x.2 ∧ (x.1*288<baseNum j*x.2 ∨
      totalNum (rows j) x.1 x.2≤slope j*x.1*x.2) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Cell0.points x hx
  · exact Cell1.points x hx
  · exact Cell2.points x hx
  · exact Cell3.points x hx
  · exact Cell4.points x hx
  · exact Cell5.points x hx
  · exact Cell6.points x hx
  · exact Cell7.points x hx
  · exact Cell8.points x hx
  · exact Cell9.points x hx

theorem checked (j : ℕ) (hj : j<10) : check j = true := by
  unfold check
  apply List.all_eq_true.mpr
  intro x hx
  unfold pointCheck
  exact decide_eq_true (points_checked j hj x hx)

end Swarm.BBFM7.BellmanExactBreakpoints

#print axioms Swarm.BBFM7.BellmanExactBreakpoints.checked
