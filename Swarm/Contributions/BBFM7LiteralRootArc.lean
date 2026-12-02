import Swarm.Contributions.BBFM7OuterFourierDamping

/-!
Sharp angular damping from the finite MGF of the literal root lag.
The exact geometric prefactor is stronger than the weighted-prefix
estimate, and avoids a dependency on the separate #308/#443 source.
-/

open Polynomial Finset BinaryResearch MeasureTheory Set
open scoped BigOperators Interval
namespace Swarm.BBFM7.LiteralRootArc

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits

noncomputable section

def unitVar (z : ℝ) : ℝ := z/(1+z)^2

lemma unitVar_pos (z : ℝ) (hz : 0 < z) : 0 < unitVar z := by
  unfold unitVar
  positivity

lemma unitVar_le (z : ℝ) (hz : 0 ≤ z) : unitVar z ≤ 1/4 := by
  unfold unitVar
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  nlinarith only [sq_nonneg (z-1)]

lemma rho_eq (z : ℝ) (hz : 0 ≤ z) : rho z = 1-2*unitVar z := by
  unfold rho unitVar
  field_simp
  ring

private lemma unit_norm (z : ℝ) (hz : 0 ≤ z) :
    ‖1+(z:ℂ)‖ = 1+z := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.norm_of_nonneg (by positivity)

private lemma ratio_norm_le_one (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) :
    ‖(1+t)/(1+(z:ℂ))‖ ≤ 1 := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  rw [norm_div,unit_norm z hz]
  apply (div_le_iff₀ (by positivity : 0 < 1+z)).2
  have h := norm_add_le (1:ℂ) t
  simpa only [norm_one,ht,one_mul] using h

private lemma ratio_norm_sq (t : ℂ) (z M : ℝ) (ht : ‖t‖ = z)
    (hM : M*z ≤ 2*(z-t.re)) :
    ‖(1+t)/(1+(z:ℂ))‖^2 ≤ 1-unitVar z*M := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  rw [norm_div,unit_norm z hz,div_pow,SourceFourierTail.norm_add_one_sq t z ht]
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  have hid : (1-unitVar z*M)*(1+z)^2 = (1+z)^2-z*M := by
    unfold unitVar
    field_simp
  rw [hid]
  nlinarith only [hM]

private lemma local_norm_le_one (z : ℝ) (t : ℂ) (m j : ℕ)
    (ht : ‖t‖ = z) : ‖localRatio z t m j‖ ≤ 1 := by
  have ht2 : ‖t^2‖ = z^2 := by rw [norm_pow,ht]
  have hc := ratio_norm_le_one (t^2) (z^2) ht2
  push_cast at hc
  rw [localRatio_bit_product, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ 1^(2*j)*1^(m-j) := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (ratio_norm_le_one t z ht) _)
      (pow_le_pow_left₀ (norm_nonneg _) hc _)
      (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = 1 := by simp

private lemma local_norm_root (z M : ℝ) (t : ℂ) (m j : ℕ)
    (ht : ‖t‖ = z) (hM : M*z ≤ 2*(z-t.re)) :
    ‖localRatio z t m j‖ ≤ (1-unitVar z*M)^j := by
  let b := 1-unitVar z*M
  have hsq := ratio_norm_sq t z M ht hM
  have hb : 0 ≤ b := (sq_nonneg _).trans hsq
  have ht2 : ‖t^2‖ = z^2 := by rw [norm_pow,ht]
  have hc := ratio_norm_le_one (t^2) (z^2) ht2
  push_cast at hc
  rw [localRatio_bit_product,norm_mul,norm_pow,norm_pow,pow_mul]
  calc
    _ ≤ b^j * 1^(m-j) :=
      mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hsq _)
        (pow_le_pow_left₀ (norm_nonneg _) hc _)
        (pow_nonneg (norm_nonneg _) _) (pow_nonneg hb _)
    _ = _ := by simp [b]

private theorem char_norm_le_one (d m : ℕ) (z : ℝ) (t : ℂ)
    (l : ℕ → ℕ) (ht : ‖t‖ = z) : ‖charProduct d m z t l‖ ≤ 1 := by
  induction d generalizing m z t l with
  | zero => simp [charProduct]
  | succ d ih =>
    rw [charProduct,norm_mul]
    have ht2 : ‖t^2‖ = z^2 := by rw [norm_pow,ht]
    calc
      _ ≤ 1*1 := mul_le_mul (local_norm_le_one z t m (m-l 0) ht)
        (ih (m/2) (z^2) (t^2) (fun i => l (i+1)) ht2)
        (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _

private lemma root_norm (d m : ℕ) (z M : ℝ) (t : ℂ) (l : ℕ → ℕ)
    (ht : ‖t‖ = z) (hM : M*z ≤ 2*(z-t.re)) :
    ‖charProduct (d+1) m z t l‖ ≤ (1-unitVar z*M)^(m-l 0) := by
  rw [charProduct,norm_mul]
  have ht2 : ‖t^2‖ = z^2 := by rw [norm_pow,ht]
  calc
    _ ≤ ‖localRatio z t m (m-l 0)‖*1 :=
      mul_le_mul_of_nonneg_left
        (char_norm_le_one d (m/2) (z^2) (t^2) (fun i => l (i+1)) ht2)
        (norm_nonneg _)
    _ = ‖localRatio z t m (m-l 0)‖ := mul_one _
    _ ≤ _ := local_norm_root z M t m (m-l 0) ht hM

private lemma base_range (z M : ℝ) (hz : 0 < z) (hM0 : 0 ≤ M) (hM2 : M < 2) :
    0 < 1-unitVar z*M ∧ 1-unitVar z*M ≤ 1 := by
  have hv := (unitVar_pos z hz).le
  have hv1 := unitVar_le z hz.le
  have hp := mul_le_mul_of_nonneg_right hv1 hM0
  constructor
  · linarith only [hp,hM2]
  · nlinarith only [mul_nonneg hv hM0]

/-- Exact normalized finite MGF, on the actual root marginal.
There is no infinite geometric approximation or changed source law. -/
theorem actual_root_mgf_sharp (d m : ℕ) (z M : ℝ)
    (hz : 0 < z) (hM0 : 0 ≤ M) (hM2 : M < 2) :
    jointExpect (d+1) m m 0 z (fun l => (1/(1-unitVar z*M))^(l 0)) ≤
      2*(1-unitVar z*M)/(2-M) := by
  let v := unitVar z
  let b := 1-v*M
  let q := 1/b
  have hv : 0 < v := unitVar_pos z hz
  have hb : 0 < b := (base_range z M hz hM0 hM2).1
  have hb1 : b ≤ 1 := (base_range z M hz hM0 hM2).2
  have hq : 1 ≤ q := (le_div_iff₀ hb).2 (by simpa using hb1)
  have hr : rho z = 1-2*v := rho_eq z hz.le
  have he : 1-rho z*q = v*(2-M)/b := by
    rw [hr]
    dsimp [q]
    field_simp [hb.ne']
    dsimp [b]
    ring
  have hf : 0 < 1-rho z*q := by rw [he]; positivity
  have hm := actual_excess_mgf m m 0 le_rfl z q hz hq
  simp only [Nat.sub_zero] at hm
  have hW : 0 < weighted (excessWeight m m 0 z) (fun _ => 1) (m+1) := by
    simpa only [Nat.sub_zero] using normalizer_pos m m 0 le_rfl z hz.le
  have hcond : (1-rho z*q)*conditional m m 0 z (fun i => q^i) ≤ 1-rho z := by
    unfold conditional
    simp only [Nat.sub_self,zero_add,Nat.sub_zero]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hW).2 hm
  have hscalar : (1-rho z*q)*(2*b/(2-M)) = 1-rho z := by
    rw [he,hr]
    field_simp [hb.ne',show 2-M ≠ 0 by linarith]
    ring
  have hc : conditional m m 0 z (fun i => q^i) ≤ 2*b/(2-M) := by
    apply le_of_mul_le_mul_left _ hf
    rwa [hscalar]
  change jointExpect (d+1) m m 0 z (fun l => q^(l 0)) ≤ 2*b/(2-M)
  rw [joint_marginal (d+1) 0 m m 0 (by omega) le_rfl z hz.le]
  exact hc

private lemma phase_norm (k : ℕ) (theta : ℝ) : ‖centerFactor k theta‖ = 1 := by
  unfold centerFactor
  rw [show -(k:ℂ)*(theta:ℂ)*Complex.I =
    ((-(k:ℝ)*theta:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Sharp exact all-depth Fourier envelope, with no large-count restriction.
For M<2 all root lags are paid by their literal finite geometric MGF. -/
theorem joint_phase_sharp (d m k : ℕ) (z theta M : ℝ)
    (hz : 0 < z) (hM0 : 0 ≤ M) (hM2 : M < 2)
    (hangle : M ≤ 2*(1-Real.cos theta)) :
    |jointPhase (d+1) m z k theta| ≤
      (1-unitVar z*M)^m*(2*(1-unitVar z*M)/(2-M)) := by
  let b := 1-unitVar z*M
  let t := centeredPoint z theta
  have hb : 0 < b := (base_range z M hz hM0 hM2).1
  have ht : ‖t‖ = z := by
    unfold t centeredPoint
    rw [norm_mul,Complex.norm_of_nonneg hz.le,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hre : t.re = z*Real.cos theta := by
    unfold t centeredPoint
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hM : M*z ≤ 2*(z-t.re) := by
    rw [hre]
    nlinarith only [mul_le_mul_of_nonneg_right hangle hz.le]
  let f : (ℕ → ℕ) → ℝ := fun l =>
    (centerFactor k theta*charProduct (d+1) m z t l).re
  let g : (ℕ → ℕ) → ℝ := fun l => b^m*(1/b)^(l 0)
  have hpw (l : ℕ → ℕ) (hl : CapOK (d+1) m l) : |f l| ≤ g l := by
    have h0 : l 0 ≤ m := by simpa using hl 0 (by omega)
    have hpow : b^(m-l 0) = b^m*(1/b)^(l 0) := by
      have h : b^m = b^(m-l 0)*b^(l 0) := by
        rw [← pow_add,Nat.sub_add_cancel h0]
      rw [h,one_div,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hb.ne'),mul_one]
    dsimp [f,g]
    calc
      _ ≤ ‖centerFactor k theta * charProduct (d+1) m z t l‖ :=
        Complex.abs_re_le_norm _
      _ = ‖charProduct (d+1) m z t l‖ := by rw [norm_mul,phase_norm,one_mul]
      _ ≤ b^(m-l 0) := root_norm d m z M t l ht hM
      _ = _ := hpow
  have hupper := joint_mono_cap (d+1) m m 0 le_rfl z hz.le f g
    (fun l hl => (le_abs_self _).trans (hpw l hl))
  have hlower := joint_mono_cap (d+1) m m 0 le_rfl z hz.le (fun l => -g l) f
    (fun l hl => (abs_le.mp (hpw l hl)).1)
  have hneg : (fun l => -g l) = (fun l => (-1:ℝ)*g l) := by
    funext l
    ring
  rw [hneg,joint_scale (d+1) m m 0 le_rfl z hz.le,neg_one_mul] at hlower
  have habs : |jointExpect (d+1) m m 0 z f| ≤ jointExpect (d+1) m m 0 z g :=
    abs_le.mpr ⟨hlower,hupper⟩
  change |jointPhase (d+1) m z k theta| ≤ _
  calc
    _ ≤ jointExpect (d+1) m m 0 z g := habs
    _ = b^m*jointExpect (d+1) m m 0 z (fun l => (1/b)^(l 0)) :=
      joint_scale (d+1) m m 0 le_rfl z hz.le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (actual_root_mgf_sharp d m z M hz hM0 hM2) (pow_nonneg hb.le _)

/-- For M<=1 the exact prefactor costs only M rather than 2M
in the exponent. The proof uses (1-M/2)(1+M)>=1. -/
theorem joint_phase_exp (d m k : ℕ) (z theta M : ℝ)
    (hz : 0 < z) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hangle : M ≤ 2*(1-Real.cos theta)) :
    |jointPhase (d+1) m z k theta| ≤
      Real.exp (-((m:ℝ)*unitVar z-1)*M) := by
  let v := unitVar z
  let b := 1-v*M
  have hM2 : M < 2 := by linarith
  have hb := base_range z M hz hM0 hM2
  have hpref : 2*b/(2-M) ≤ 1+M := by
    apply (div_le_iff₀ (by linarith : 0 < 2-M)).2
    nlinarith only [hb.2,mul_nonneg hM0 (sub_nonneg.mpr hM1)]
  have hpref' : 2*b/(2-M) ≤ Real.exp M :=
    hpref.trans (by simpa only [add_comm M 1] using Real.add_one_le_exp M)
  have hbe : b ≤ Real.exp (-v*M) := by
    dsimp [b]
    linarith only [Real.add_one_le_exp (-v*M)]
  have hpow := pow_le_pow_left₀ hb.1.le hbe m
  rw [← Real.exp_nat_mul] at hpow
  calc
    _ ≤ b^m*(2*b/(2-M)) := joint_phase_sharp d m k z theta M hz hM0 hM2 hangle
    _ ≤ Real.exp ((m:ℝ)*(-v*M))*Real.exp M :=
      mul_le_mul hpow hpref' (div_nonneg (mul_nonneg (by norm_num) hb.1.le)
        (by linarith : 0 ≤ 2-M)) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem source_phase_exp (m k : ℕ) (z theta M : ℝ)
    (hz : 0 < z) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hangle : M ≤ 2*(1-Real.cos theta)) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-((m:ℝ)*unitVar z-1)*M) := by
  have h := joint_phase_exp (Nat.log 2 m) m k z theta M hz hM0 hM1 hangle
  rwa [jointPhase_eq _ m (Nat.lt_pow_succ_log_self (by norm_num) m) z hz.le] at h

/-- This is the exact physical middle arc needed by the polar scalar budget.
Its exponent improves the previously charged mv-2 to mv-1. -/
theorem source_middle (m k : ℕ) (z theta : ℝ) (hz : 0 < z)
    (ht : 0 ≤ theta) (ht1 : theta ≤ 1) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-(9/10)*((m:ℝ)*unitVar z-1)*theta^2) := by
  have ht2 : theta^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 1+theta by linarith)]
  have hcos := RetainedFourier.GoodPath.cosine_low theta
    (by rwa [abs_of_nonneg ht])
  have h := source_phase_exp m k z theta ((9/10)*theta^2) hz
    (by positivity) (by nlinarith only [ht2])
    (by linarith only [hcos])
  have he : -((m:ℝ)*unitVar z-1)*((9/10)*theta^2) =
      -(9/10)*((m:ℝ)*unitVar z-1)*theta^2 := by ring
  rwa [he] at h

theorem source_high (m k : ℕ) (z theta : ℝ) (hz : 0 < z)
    (ht : 1 ≤ theta) (htp : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-(9/10)*((m:ℝ)*unitVar z-1)) := by
  have hc := RetainedFourier.GoodPath.cosine_low (1:ℝ) (by norm_num)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1) htp ht
  have h := source_phase_exp m k z theta (9/10) hz (by norm_num) (by norm_num)
    (by norm_num at hc; linarith only [hc,hcos])
  have he : -((m:ℝ)*unitVar z-1)*(9/10) =
      -(9/10)*((m:ℝ)*unitVar z-1) := by ring
  rwa [he] at h

end
end Swarm.BBFM7.LiteralRootArc

#print axioms Swarm.BBFM7.LiteralRootArc.actual_root_mgf_sharp
#print axioms Swarm.BBFM7.LiteralRootArc.source_middle
#print axioms Swarm.BBFM7.LiteralRootArc.source_high
