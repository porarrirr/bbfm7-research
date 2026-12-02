import Swarm.Contributions.BBFM7RecoveredReserveCell
import Swarm.Contributions.BBFM7AggregateLoss

/-! Transport the improved envelope to the actual finite joint law,
including its root reweighting normalization. -/

namespace Swarm.BBFM7.RecoveredReserve
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits

noncomputable section

lemma rho_eq (z : ℝ) (hz : 0 ≤ z) : rho z = 1-2*v z := by
  rw [v_eq z hz]
  unfold rho
  field_simp [show 1+z ≠ 0 by linarith]
  ring

theorem q_strict (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1/3) :
    q z < oldQ z := by
  have hc : 0 < v (z^2) := by rw [v_eq _ (sq_nonneg z)]; positivity
  have hk : K z < v z := by unfold K; linarith
  have hv := v_le_quarter z
  have hd : 0 < 1-v z/16 := by linarith
  have hd' : 0 < 1-K z/16 := by linarith
  unfold q oldQ
  apply (div_lt_div_iff₀ hd' hd).2
  linarith

/-- Exact root MGF of the literal joint distribution, with a
geometric *upper bound* rather than replacement by a geometric law. -/
theorem actual_root_mass (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1/3) :
    jointExpect (d+1) m m 0 z (fun l => q z^(l 0)) ≤
      (1-rho z)/(1-rho z*q z) := by
  have hq := (q_comparison z hz.le hz').1
  have hratio : rho z*q z < 1 := by
    rw [rho_eq z hz.le]
    exact root_ratio_lt_one z hz hz'
  have hden := sub_pos.mpr hratio
  have h := actual_excess_mgf m m 0 le_rfl z (q z) hz hq
  rw [joint_marginal (d+1) 0 m m 0 (by omega) le_rfl z hz.le
    (fun l => q z^l)]
  simp only [pathExpect,conditional,Nat.sub_self,Nat.zero_add,Nat.sub_zero]
  have hW : 0 < weighted (excessWeight m m 0 z) (fun _ => 1) (m+1) := by
    simpa only [Nat.sub_zero] using normalizer_pos m m 0 le_rfl z hz.le
  apply (div_le_div_iff₀ hW hden).2
  simpa only [Nat.sub_zero,mul_comm,mul_left_comm,mul_assoc] using h

theorem root_mass_formula (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1/3) :
    (1-rho z)/(1-rho z*q z) =
      2*v z*(1-K z/16)/(2*v z-K z/16) := by
  have hv : 0 < v z := by rw [v_eq _ hz.le]; positivity
  have hk := (K_bounds z hz.le hz').2
  have hV := v_le_quarter z
  have h1 : 1-K z/16 ≠ 0 := by linarith
  have h2 : 2*v z-K z/16 ≠ 0 := by linarith
  have h3 : 1-(1-2*v z)*q z ≠ 0 := by
    have h := root_ratio_lt_one z hz hz'
    linarith
  have h4 : v z*32-K z ≠ 0 := by linarith
  have h5 : 16-K z ≠ 0 := by linarith
  rw [rho_eq z hz.le]
  unfold q at h3 ⊢
  field_simp [h1,h2,h3,h4,h5]
  ; ring_nf

/-- All nonnegative signed-error payments decrease when the recovered
root factor replaces the old polar reweight. This applies to the
actual centered square, adverse positive part and cubic cross cost. -/
theorem actual_weighted_payment_le_old (d m : ℕ) (z : ℝ)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) (f : (ℕ → ℕ) → ℝ)
    (hf : ∀ l, CapOK d m l → 0 ≤ f l) :
    jointExpect d m m 0 z (fun l => q z^(l 0)*f l) ≤
      jointExpect d m m 0 z (fun l => oldQ z^(l 0)*f l) := by
  have hq := q_comparison z hz hz'
  apply joint_mono_cap d m m 0 le_rfl z hz
  intro l hl
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hq.1])
    hq.2 (l 0)) (hf l hl)

/-- Full source-law payment for a nonnegative payoff: both the path
modulus and the root reweight are derived, not supplied hypotheses. -/
theorem actual_weighted_cell_payment (d m : ℕ) (l z Z theta : ℝ)
    (hm : 2048 ≤ m) (hl : 0 ≤ l) (hlz : l ≤ z) (hzZ : z ≤ Z)
    (hz' : z ≤ 1/3) (ht : 0 ≤ theta) (ha : theta ≤ 1/4)
    (f : (ℕ → ℕ) → ℝ) (hf : ∀ lag, CapOK (d+3) m lag → 0 ≤ f lag) :
    jointExpect (d+3) m m 0 z (fun lag =>
      ‖charProduct (d+3) m z (centeredPoint z theta) lag‖*f lag) ≤
      Real.exp (-((m:ℝ)*z)*g l Z*theta^2)*
        jointExpect (d+3) m m 0 z (fun lag => q z^(lag 0)*f lag) := by
  have hz := hl.trans hlz
  have h := joint_mono_cap (d+3) m m 0 le_rfl z hz
    (fun lag => ‖charProduct (d+3) m z (centeredPoint z theta) lag‖*f lag)
    (fun lag => Real.exp (-((m:ℝ)*z)*g l Z*theta^2)*(q z^(lag 0)*f lag))
    (fun lag hcap => by
      have h := literal_cell_envelope d m l z Z theta lag hm hl hlz hzZ hz' ht ha hcap
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (hf lag hcap))
  rw [joint_scale (d+3) m m 0 le_rfl z hz] at h
  exact h

end
end Swarm.BBFM7.RecoveredReserve

#print axioms Swarm.BBFM7.RecoveredReserve.actual_root_mass
#print axioms Swarm.BBFM7.RecoveredReserve.root_mass_formula
#print axioms Swarm.BBFM7.RecoveredReserve.actual_weighted_cell_payment
#print axioms Swarm.BBFM7.RecoveredReserve.actual_weighted_payment_le_old
