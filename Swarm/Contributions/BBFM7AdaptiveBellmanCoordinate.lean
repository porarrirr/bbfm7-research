import Swarm.Contributions.BBFM7AdaptiveBellmanMoments
import Swarm.Contributions.BBFM7OuterEndpoints

/-! Exact equality of the Fourier reference mean and the coverage
reference mean. Zero-row padding permits six explicit Bellman strides
without an extra assumption about the physical depth. -/
namespace Swarm.BBFM7.AdaptiveBellmanCoordinate
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open AdaptiveBellmanMoments AdaptiveBellmanRounding
open Finset
noncomputable section

lemma refMean_succ_zero (d m : ℕ) (z : ℝ) (hm : m<2^d) :
    refMean (d+1) m z=refMean d m z := by
  unfold refMean
  rw [Finset.sum_range_succ,levelRow_div,Nat.div_eq_of_lt hm]
  simp

theorem refMean_pad (d m r : ℕ) (z : ℝ) (hm : m<2^d) :
    refMean (d+r) m z=refMean d m z := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : m<2^(d+r) := hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.add_succ,refMean_succ_zero _ m z h,ih]

theorem adaptive_depth_exhausts (m : ℕ) : m<2^(Nat.log 2 m+6) :=
  (Nat.lt_pow_succ_log_self (by norm_num) m).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The reference mean is literally the same sum used in #397,
including the floors and the exact last nonzero row. -/
theorem reference_mean_eq_coverage (m : ℕ) (z : ℝ) :
    refMean (Nat.log 2 m+6) m z=OuterEndpoints.mean m z := by
  have h := refMean_pad (Nat.log 2 m+1) m 5 z
    (Nat.lt_pow_succ_log_self (by norm_num) m)
  change refMean (Nat.log 2 m+6) m z=refMean (Nat.log 2 m+1) m z at h
  rw [h]
  unfold refMean OuterEndpoints.mean
  apply Finset.sum_congr rfl
  intro i _
  rw [levelRow_div,levelTilt_pow]
  unfold OuterEndpoints.term OuterEndpoints.p probability
  push_cast
  ring

/-- At the literal #397 largeShift coordinate, all three moment
budgets used by the polar lower bound have only physical hypotheses. -/
theorem actual_large_shift_moments (m k : ℕ) (z : ℝ)
    (hm : 2048 ≤ m) (hz : 0<z) (hz1 : z ≤ 1/3)
    (hN : 49 ≤ (m:ℝ)*z) (hk : (k:ℝ)=OuterEndpoints.largeShift m z) :
    ∃ j : ℕ, j<10 ∧ (BellmanExactBreakpoints.left j:ℝ)/288 ≤ z ∧
      z ≤ (BellmanExactBreakpoints.right j:ℝ)/288 ∧
      (let d := Nat.log 2 m+6
       let N := (m:ℝ)*z
       let E := jointExpect d m m 0 z
       let W := fun l : ℕ → ℕ => (1/(1-variance (probability z)/16))^(l 0)
       E W ≤ 32/31 ∧
       E (fun l => W l*(refMean d m z-meanLoss d z l-(k:ℝ))^2) ≤
         (32/31:ℝ)*(D j)^2*N ∧
       E (fun l => W l*max 0 ((k:ℝ)+meanLoss d z l-refMean d m z)) ≤
         (32/31:ℝ)*D j*Real.sqrt N) := by
  obtain ⟨j,hj,hl,hu⟩ := adaptive_cover z hz hz1
  refine ⟨j,hj,hl,hu,?_⟩
  apply actual_shift_one_moments (Nat.log 2 m) m j k z hm hj hz hl hu hN
  rw [reference_mean_eq_coverage]
  exact hk

end
end Swarm.BBFM7.AdaptiveBellmanCoordinate

#print axioms Swarm.BBFM7.AdaptiveBellmanCoordinate.reference_mean_eq_coverage
#print axioms Swarm.BBFM7.AdaptiveBellmanCoordinate.actual_large_shift_moments
