import Swarm.Contributions.BBFM7CompositionSourceEdge99
import Swarm.Contributions.BBFM7ShiftFourCoverage

/-!
Actual edge alternative of the verified lower-row coverage is discharged.
This is a source-level partition: the first disjunct is the original
coefficient inequality, not a remaining edge hypothesis.
-/

open Polynomial
open Swarm.BBFM7.ShiftFourCoverage
open Swarm.BBFM7.CompositionSourceEdge99

namespace Swarm.BBFM7.EdgeDischargedCoverage

theorem edge_or_remaining_domains (m k : ℕ) (hm : 2048 ≤ m) (hk : 1 ≤ k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
        ((numB (2*m)).coeff k)^2 ∨
      LowerAdmissible m (k:ℝ) ∨
      CentralIntervalChain.fineMean m (Nat.log 2 m+1)
        (Real.exp (-(128/(m:ℝ)))) - 5*(m:ℝ)/128 ≤ (k:ℝ) := by
  rcases lower_integer_partition m hm k with he | ho | hc
  · exact Or.inl (source_edge99 m k hm hk he)
  · exact Or.inr (Or.inl ho)
  · exact Or.inr (Or.inr hc)

end Swarm.BBFM7.EdgeDischargedCoverage

#print axioms Swarm.BBFM7.EdgeDischargedCoverage.edge_or_remaining_domains
