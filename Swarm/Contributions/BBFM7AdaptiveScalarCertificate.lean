import Swarm.Contributions.BBFM7AdaptiveScalarCell0
import Swarm.Contributions.BBFM7AdaptiveScalarCell1
import Swarm.Contributions.BBFM7AdaptiveScalarCell2
import Swarm.Contributions.BBFM7AdaptiveScalarCell3
import Swarm.Contributions.BBFM7AdaptiveScalarCell4
import Swarm.Contributions.BBFM7AdaptiveScalarCell5
import Swarm.Contributions.BBFM7AdaptiveScalarCell6
import Swarm.Contributions.BBFM7AdaptiveScalarCell7
import Swarm.Contributions.BBFM7AdaptiveScalarCell8
import Swarm.Contributions.BBFM7AdaptiveScalarCell9

namespace Swarm.BBFM7.AdaptiveScalarGuard

theorem all_accepted (j : ℕ) (hj : j<10) : Accepted (cell j) := by
  interval_cases j <;> first
    | exact accepted0
    | exact accepted1
    | exact accepted2
    | exact accepted3
    | exact accepted4
    | exact accepted5
    | exact accepted6
    | exact accepted7
    | exact accepted8
    | exact accepted9

/-- No external acceptance premise. This is the exact scalar guard of
#479 (with a strict extra reserve of 1/20), for every actual variance at
least the lower physical cell bound. -/
theorem scalar_guard (j : ℕ) (hj : j<10) (V : ℝ)
    (hV : (cell j).vl*(cell j).n≤V) :
    let a := cell j
    tailBound a.dh a.s0+1/50000 ≤
      5/4-tailBound (1/2) a.s0-(1/(12*V))*evenBound (1/2) 2-
      a.q*evenBound (1/2) 3-a.c2*evenBound a.d 2-
      a.c4*evenBound a.d 3-a.c6*evenBound a.d 4-1/20 :=
  accepted_scalar (cell j) (all_accepted j hj) V hV

end Swarm.BBFM7.AdaptiveScalarGuard
#print axioms Swarm.BBFM7.AdaptiveScalarGuard.scalar_guard
