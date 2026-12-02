import Swarm.Contributions.BBFM7LargeTiltIntegerCell0
import Swarm.Contributions.BBFM7LargeTiltIntegerCell1
import Swarm.Contributions.BBFM7LargeTiltIntegerCell2
import Swarm.Contributions.BBFM7LargeTiltIntegerCell3
import Swarm.Contributions.BBFM7LargeTiltIntegerCell4
import Swarm.Contributions.BBFM7LargeTiltIntegerCell5
import Swarm.Contributions.BBFM7LargeTiltIntegerCell6
import Swarm.Contributions.BBFM7LargeTiltIntegerCell7
import Swarm.Contributions.BBFM7LargeTiltIntegerCell8
import Swarm.Contributions.BBFM7LargeTiltIntegerCell9

namespace Swarm.BBFM7.BellmanExactBreakpoints

theorem row_guards (j : ℕ) (hj : j<10) :
    List.Forall₂ (RowOK (right j)) [1,2,4,8,16,32] (rows j) := by
  interval_cases j
  · exact rowGuards0
  · exact rowGuards1
  · exact rowGuards2
  · exact rowGuards3
  · exact rowGuards4
  · exact rowGuards5
  · exact rowGuards6
  · exact rowGuards7
  · exact rowGuards8
  · exact rowGuards9

theorem points_checked (j : ℕ) (hj : j<10) (x : ℕ × ℕ) (hx : x∈endpoints j) :
    0<x.2 ∧ (x.1*288<baseNum j*x.2 ∨
      totalNum (rows j) x.1 x.2≤slope j*x.1*x.2) := by
  interval_cases j <;> first
    | exact points0 x hx
    | exact points1 x hx
    | exact points2 x hx
    | exact points3 x hx
    | exact points4 x hx
    | exact points5 x hx
    | exact points6 x hx
    | exact points7 x hx
    | exact points8 x hx
    | exact points9 x hx

theorem checked (j : ℕ) (hj : j<10) : check j = true := by
  unfold check
  apply List.all_eq_true.mpr
  intro x hx
  unfold pointCheck
  exact decide_eq_true (points_checked j hj x hx)

end Swarm.BBFM7.BellmanExactBreakpoints

#print axioms Swarm.BBFM7.BellmanExactBreakpoints.checked
