import Swarm.Contributions.BBFM7OuterFourierDamping
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Literal high-frequency bounds at N >= 128, with unconditional
normalized constants. The all-path and root-cut source transports
are adapted from the audited #410 module. No cell-specific variance
upper bound is needed in either high-frequency interval. -/

open Finset MeasureTheory Set Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.LiteralHighTail128

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SignedError
open ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open ActualSignedArc128 OuterReferenceMoments OuterDependentMoments

noncomputable section
set_option maxHeartbeats 3000000

private lemma list_sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma groupTotal_dyadicLayers (m d : ℕ) (z theta B : ℝ) (lag : ℕ → ℕ) :
    groupTotal theta B (dyadicLayers m d 0 z lag) =
      ∑ i ∈ range (d + 1), ((m / 2 ^ i : ℕ) : ℝ) *
        min (2 * clipped theta B (probability (levelTilt i z), (2 : ℝ) ^ i))
          (clipped theta B (probability ((levelTilt i z) ^ 2), 2 * (2 : ℝ) ^ i)) := by
  unfold groupTotal dyadicLayers
  rw [List.map_map, list_sum_map_range]
  apply Finset.sum_congr rfl
  intro i _
  have hlt : ∀ (n : ℕ) (w : ℝ), levelTilt n w = w ^ (2 ^ n) := by
    intro n; induction n with
    | zero => intro w; simp [levelTilt]
    | succ k ih =>
      intro w
      simp only [levelTilt, ih (w ^ 2)]
      rw [← pow_mul, ← pow_succ']
  dsimp [Function.comp_apply, groupPay]
  rw [hlt i z]

private lemma exp_nat (t : ℝ) (n : ℕ) :
    Real.exp ((n:ℝ)*t) = (Real.exp t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,ih,pow_succ]

private lemma exp_one_upper : Real.exp 1 ≤ 11/4 := by
  have h := Real.exp_bound' (x := (1:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private lemma exp_two_upper : Real.exp 2 ≤ 8 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_upper 2
  rw [← exp_nat] at h
  norm_num at h
  linarith

private lemma variance_at_one (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 1) : 3/16 ≤ v t := by
  have h := v_lower_of_exp_le t 3 ht
    ((Real.exp_le_exp.mpr hh).trans (exp_one_upper.trans (by norm_num)))
  norm_num at h
  exact h

private lemma variance_at_two (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 2) : 8/81 ≤ v t := by
  have h := v_lower_of_exp_le t 8 ht
    ((Real.exp_le_exp.mpr hh).trans exp_two_upper)
  norm_num at h
  exact h

private lemma cos_one_bound : Real.cos 1 ≤ 13/24 := by
  have hs := Real.sin_ge_sub_cube (show 0 ≤ (1:ℝ)/2 by norm_num)
  have hs' : (23:ℝ)/48 ≤ Real.sin (1/2) := by
    norm_num at hs ⊢
    linarith
  have hc := Real.cos_two_mul_eq_one_sub (1/2:ℝ)
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/48) hs' 2
  norm_num at hc
  nlinarith only [hc,hsq]

private lemma cos_two_bound : Real.cos 2 ≤ -7/18 := by
  have hs := Real.sin_ge_sub_cube (show 0 ≤ (1:ℝ) by norm_num)
  have hs' : (5:ℝ)/6 ≤ Real.sin 1 := by
    norm_num at hs ⊢
    linarith
  have hc := Real.cos_two_mul_eq_one_sub (1:ℝ)
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/6) hs' 2
  norm_num at hc
  nlinarith only [hc,hsq]

private lemma cos_double_bound (x : ℝ) (hx : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.cos (2*x) ≤ -7/18 := by
  by_cases h : 2*x ≤ Real.pi
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) h
      (by linarith only [hx] : 2 ≤ 2*x)).trans cos_two_bound
  · have hl : 2 ≤ 2*Real.pi-2*x := by linarith [Real.pi_gt_three]
    have hu : 2*Real.pi-2*x ≤ Real.pi := by linarith
    have he : Real.cos (2*Real.pi-2*x) = Real.cos (2*x) := by
      rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      ring
    rw [← he]
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hu hl).trans cos_two_bound

/-- For every actual row at the desired small-tilt cutoff, select a
dyadic layer whose angular stride is in [1,2]. The resulting bound
is stronger than the unnormalized one used in the original checker. -/
theorem literal_middle_phase (m k : ℕ) (lam theta : ℝ)
    (hl : 0 < lam) (hN : 128 ≤ (m : ℝ)*lam)
    (ht_lo : 2*lam ≤ theta) (ht_hi : theta ≤ 1) :
    |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta| ≤
      Real.exp (-(3/50)*(m:ℝ)*theta) := by
  let d := Nat.log 2 m
  let z := Real.exp (-lam)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm_lt : m < 2^(d+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have ht_pos : 0 < theta := by linarith only [hl,ht_lo]
  have hmt : 256 ≤ (m:ℝ)*theta := by
    have h := mul_le_mul_of_nonneg_left ht_lo (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
    linarith only [h,hN]
  have hex : ∃ n : ℕ, 2 ≤ (2:ℝ)^n*theta := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2/theta)
    refine ⟨n,?_⟩
    have h2n : ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        push_cast
        rw [pow_succ]
        have : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
        linarith only [ih,this]
    have h1 : 2/theta < (2:ℝ)^n := lt_of_lt_of_le hn (h2n n)
    exact ((div_lt_iff₀ ht_pos).mp h1).le
  classical
  let n0 := Nat.find hex
  have hn0_ge : 2 ≤ (2:ℝ)^n0*theta := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra h0
    have h : n0 = 0 := Nat.eq_zero_of_not_pos h0
    rw [h,pow_zero,one_mul] at hn0_ge
    linarith only [ht_hi,hn0_ge]
  let i := n0-1
  have hi_succ : i+1 = n0 := by omega
  have hi_lt_two : (2:ℝ)^i*theta < 2 := by
    have hmin := Nat.find_min hex (show i<n0 by omega)
    push Not at hmin
    exact hmin
  have hi_ge_one : 1 ≤ (2:ℝ)^i*theta := by
    have hpow : (2:ℝ)^n0 = 2*(2:ℝ)^i := by rw [← hi_succ,pow_succ]; ring
    rw [hpow] at hn0_ge
    linarith only [hn0_ge]
  have hi_lt_d : i < d+1 := by
    have hw : (2:ℝ)^i < (m:ℝ) :=
      lt_of_mul_lt_mul_right (lt_of_lt_of_le hi_lt_two
        (show 2 ≤ (m:ℝ)*theta by linarith only [hmt])) ht_pos.le
    have hmd : (m:ℝ) < (2:ℝ)^(d+1) := by exact_mod_cast hm_lt
    by_contra hge
    push Not at hge
    have hpow : (2:ℝ)^(d+1) ≤ (2:ℝ)^i :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hge
    linarith only [hw,hmd,hpow]
  have hti_le : lam*(2:ℝ)^i ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ht_lo (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) i)
    nlinarith only [h,hi_lt_two]
  have hcos_1 : 11/24 ≤ 1-Real.cos ((2:ℝ)^i*theta) := by
    have h := (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (show (2:ℝ)^i*theta ≤ Real.pi by linarith [Real.pi_gt_three,hi_lt_two])
      hi_ge_one).trans cos_one_bound
    linarith only [h]
  have hcos_2 : 25/18 ≤ 1-Real.cos (2*(2:ℝ)^i*theta) := by
    have h := cos_double_bound ((2:ℝ)^i*theta) hi_ge_one hi_lt_two.le
    rw [show 2*(2:ℝ)^i*theta = 2*((2:ℝ)^i*theta) by ring]
    linarith only [h]
  have hv1_ge : 3/16 ≤ v (lam*(2:ℝ)^i) := variance_at_one _ (by positivity) hti_le
  have hv2_ge : 8/81 ≤ v (2*(lam*(2:ℝ)^i)) :=
    variance_at_two _ (by positivity) (by linarith only [hti_le])
  -- Pointwise bound on every CapOK path
  have hpath : ∀ lag, CapOK (d + 1) m lag →
      |(centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) lag).re| ≤
        Real.exp (-(3/50)*(m:ℝ)*theta) := by
    intro lag hcap
    have hlag : ∀ j ≤ d, lag j ≤ m / 2 ^ j := fun j hj => hcap j (Nat.lt_succ_of_le hj)
    have hrot := actual_rotated (d + 1) m z theta k lag hz.le hcap
    -- |(centerFactor * charProduct).re| <= ‖rawProd (actualBits ...) theta‖ <= retained 0 (bernoulli ...)
    have hre_le : |(centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) lag).re| ≤
        retained 0 ((actualBits (d + 1) m z lag).map (fun a => bernoulli a.1 (a.2 * theta))) := by
      have h1 : |(centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) lag).re| ≤
          ‖centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) lag‖ :=
        Complex.abs_re_le_norm _
      have hnorm_c : ‖centerFactor k theta‖ = 1 := by
        unfold centerFactor
        rw [show -(k : ℂ) * (theta : ℂ) * Complex.I = ((-(k : ℝ) * theta : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      -- Use rotated_product_error? Even simpler: actual_rotated gives
      -- (centerFactor * charProduct).re = rotated (actualBits ...) theta k
      -- = (cis (-k*theta) * rawProd ...).re, and |re| <= ‖prod‖ <= ∏ damp = retained 0!
      rw [hrot]
      unfold rotated
      have hbs : ∀ a ∈ actualBits (d + 1) m z lag, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
        rw [actualBits_dyadic]
        exact path_probs _ (dyadic_layers_ok m d 0 z lag hz.le hz1 hlag (Nat.zero_le _))
      have hfold_eq : ∀ (bs : List (ℝ × ℝ)) (phi : ℝ),
          (∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1) →
          |Real.cos phi * ((bs.map (fun a => toComplex (bernoulli a.1 (a.2 * theta)))).prod).re -
            Real.sin phi * ((bs.map (fun a => toComplex (bernoulli a.1 (a.2 * theta)))).prod).im| ≤
          retained 0 (bs.map (fun a => bernoulli a.1 (a.2 * theta))) := by
        intro bs phi hbs
        let fs := bs.map (fun a => bernoulli a.1 (a.2 * theta))
        have hvalid : ∀ f ∈ fs, Valid f := by
          intro f hf; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
          exact valid_bernoulli a.1 (a.2 * theta) (hbs a ha).1 (hbs a ha).2
        have hvf := valid_fold fs hvalid
        have hcf := complex_fold fs
        have hdf := damp_fold fs
        have hre_z : ((fs.map toComplex).prod).re = (RetainedFourier.fold fs).re := by
          rw [← hcf]; rfl
        have him_z : ((fs.map toComplex).prod).im = (RetainedFourier.fold fs).im := by
          rw [← hcf]; rfl
        have hmap_eq : bs.map (fun a => toComplex (bernoulli a.1 (a.2 * theta))) = fs.map toComplex := by
          dsimp [fs]; rw [List.map_map]; rfl
        change |Real.cos phi * ((bs.map (fun a => toComplex (bernoulli a.1 (a.2 * theta)))).prod).re -
            Real.sin phi * ((bs.map (fun a => toComplex (bernoulli a.1 (a.2 * theta)))).prod).im| ≤
          retained 0 fs
        rw [hmap_eq, hre_z, him_z, ← hdf]
        have hnorm_z : (RetainedFourier.fold fs).re ^ 2 + (RetainedFourier.fold fs).im ^ 2 ≤
            (RetainedFourier.fold fs).damp ^ 2 := by
          have := hvf.2.1
          change _ ≤ _ at this
          exact this
        have hcs : (Real.cos phi * (RetainedFourier.fold fs).re -
            Real.sin phi * (RetainedFourier.fold fs).im) ^ 2 ≤
            (Real.cos phi ^ 2 + Real.sin phi ^ 2) *
              ((RetainedFourier.fold fs).re ^ 2 + (RetainedFourier.fold fs).im ^ 2) := by
          nlinarith only [sq_nonneg (Real.cos phi * (RetainedFourier.fold fs).im +
            Real.sin phi * (RetainedFourier.fold fs).re)]
        rw [Real.cos_sq_add_sin_sq, one_mul] at hcs
        have hd_nn : 0 ≤ (RetainedFourier.fold fs).damp := hvf.1
        exact abs_le_of_sq_le_sq (hcs.trans hnorm_z) hd_nn
      have hraw_eq : ((factors (actualBits (d + 1) m z lag) theta).map toComplex).prod =
          ((actualBits (d + 1) m z lag).map (fun a => toComplex (bernoulli a.1 (a.2 * theta)))).prod := by
        unfold factors; rw [List.map_map]; rfl
      rw [hraw_eq]
      exact hfold_eq _ _ hbs
    rw [actualBits_dyadic] at hre_le
    have hdamp := dyadic_allpath_damping m d 0 z lag hz.le hz1 hlag (Nat.zero_le _)
      theta 1 (by norm_num) 0
    simp only [Nat.cast_zero, add_zero, zero_mul] at hdamp
    have hgt : (3/50)*(m:ℝ)*theta ≤
        groupTotal theta 1 (dyadicLayers m d 0 z lag) := by
      rw [groupTotal_dyadicLayers]
      have hsingle : ((m / 2 ^ i : ℕ) : ℝ) *
            min (2 * clipped theta 1 (probability (levelTilt i z), (2 : ℝ) ^ i))
              (clipped theta 1 (probability ((levelTilt i z) ^ 2), 2 * (2 : ℝ) ^ i)) ≤
          ∑ j ∈ range (d + 1), ((m / 2 ^ j : ℕ) : ℝ) *
            min (2 * clipped theta 1 (probability (levelTilt j z), (2 : ℝ) ^ j))
              (clipped theta 1 (probability ((levelTilt j z) ^ 2), 2 * (2 : ℝ) ^ j)) := by
        apply Finset.single_le_sum
          (f := fun j => ((m / 2 ^ j : ℕ) : ℝ) *
            min (2 * clipped theta 1 (probability (levelTilt j z), (2 : ℝ) ^ j))
              (clipped theta 1 (probability ((levelTilt j z) ^ 2), 2 * (2 : ℝ) ^ j)))
          (fun j _ => ?_) (mem_range.mpr hi_lt_d)
        have hj := levelTilt_range j z hz hz1
        have hp1 : 0 ≤ probability (levelTilt j z) ∧ probability (levelTilt j z) ≤ 1 := by
          unfold probability
          exact ⟨div_nonneg hj.1.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have hp2 : 0 ≤ probability ((levelTilt j z) ^ 2) ∧ probability ((levelTilt j z) ^ 2) ≤ 1 := by
          unfold probability
          exact ⟨div_nonneg (sq_nonneg _) (by positivity),
            (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (levelTilt j z)])⟩
        exact mul_nonneg (Nat.cast_nonneg _)
          (le_min (mul_nonneg (by norm_num) (clipped_nonneg _ _ (by norm_num) _ hp1.1 hp1.2))
            (clipped_nonneg _ _ (by norm_num) _ hp2.1 hp2.2))
      have hti : levelTilt i z = Real.exp (-(lam * (2 : ℝ) ^ i)) := by
        dsimp [z]; rw [levelTilt_exp_neg]; unfold D stride; push_cast; rfl
      have hti2 : (levelTilt i z) ^ 2 = Real.exp (-(2 * (lam * (2 : ℝ) ^ i))) := by
        rw [hti, pow_two, ← Real.exp_add]; congr 1; ring
      have hmin_ge : (1/8:ℝ) ≤
          min (2*clipped theta 1 (probability (levelTilt i z),(2:ℝ)^i))
            (clipped theta 1 (probability ((levelTilt i z)^2),2*(2:ℝ)^i)) := by
        apply le_min
        · unfold clipped angular
          rw [hti,variance_probability_exp_neg]
          have h1 : 1/16 ≤ v (lam*(2:ℝ)^i)*(1-Real.cos ((2:ℝ)^i*theta)) := by
            have h := mul_le_mul hv1_ge hcos_1 (by norm_num) (by linarith only [hv1_ge])
            linarith only [h]
          have h2 : 1/16 ≤ min (v (lam*(2:ℝ)^i)*(1-Real.cos ((2:ℝ)^i*theta))) 1 :=
            le_min h1 (by norm_num)
          linarith only [h2]
        · unfold clipped angular
          rw [hti2,variance_probability_exp_neg]
          have h1 : 1/8 ≤ v (2*(lam*(2:ℝ)^i))*(1-Real.cos (2*(2:ℝ)^i*theta)) := by
            have h := mul_le_mul hv2_ge hcos_2 (by norm_num) (by linarith only [hv2_ge])
            linarith only [h]
          exact le_min h1 (by norm_num)
      have hcap_ge : (12/25)*(m:ℝ)*theta ≤ ((m/2^i:ℕ):ℝ) := by
        have hdiv : (m : ℝ) - (2 : ℝ) ^ i ≤ ((m / 2 ^ i : ℕ) : ℝ) * (2 : ℝ) ^ i := by
          have hdm := Nat.div_add_mod m (2 ^ i)
          have hml := Nat.mod_lt m (pow_pos (by norm_num : 0 < 2) i)
          have hdm_r : ((m / 2 ^ i : ℕ) : ℝ) * (2 : ℝ) ^ i + ((m % 2 ^ i : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast (by linarith only [hdm] : m / 2 ^ i * 2 ^ i + m % 2 ^ i = m)
          have hml_r : ((m % 2 ^ i : ℕ) : ℝ) < (2 : ℝ) ^ i := by exact_mod_cast hml
          linarith only [hdm_r, hml_r]
        have h1 : (m : ℝ) / (2 : ℝ) ^ i - 1 ≤ ((m / 2 ^ i : ℕ) : ℝ) := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
          rw [sub_le_iff_le_add, div_le_iff₀ hpos]
          linarith only [hdiv]
        have h2 : (m:ℝ)*theta/2 ≤ (m:ℝ)/(2:ℝ)^i := by
          rw [le_div_iff₀ (show 0 < (2:ℝ)^i by positivity)]
          have h := mul_le_mul_of_nonneg_left hi_lt_two.le (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
          nlinarith only [h]
        linarith only [h1,h2,hmt]
      have hmul := mul_le_mul hcap_ge hmin_ge (by norm_num) (Nat.cast_nonneg _)
      have hrew : ((12/25)*(m:ℝ)*theta)*(1/8) = (3/50)*(m:ℝ)*theta := by ring
      linarith only [hsingle,hmul,hrew]
    have hexp_le : Real.exp (-groupTotal theta 1 (dyadicLayers m d 0 z lag)) ≤
        Real.exp (-(3/50)*(m:ℝ)*theta) := by
      apply Real.exp_le_exp.mpr; linarith only [hgt]
    exact hre_le.trans (hdamp.trans hexp_le)
  -- Average over jointExpect
  rw [← jointPhase_eq (d + 1) m hm_lt z hz.le k theta, jointPhase]
  let B := Real.exp (-(3/50)*(m:ℝ)*theta)
  have hhi := joint_mono_cap (d + 1) m m 0 le_rfl z hz.le _ (fun _ => B)
    (fun lag hcap => (le_abs_self _).trans (hpath lag hcap))
  rw [joint_const (d + 1) m m 0 le_rfl z hz.le B] at hhi
  have hlo := joint_mono_cap (d + 1) m m 0 le_rfl z hz.le (fun _ => -B) _
    (fun lag hcap => by
      have := (abs_le.mp (hpath lag hcap)).1
      exact this)
  rw [joint_const (d + 1) m m 0 le_rfl z hz.le (-B)] at hlo
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma unit_high_decay_12 (t : ℂ) (z : ℝ) (ht : ‖t‖ = z)
    (hz : 7/8 ≤ z) (hz1 : z ≤ 1) (hre : t.re ≤ (13/24)*z) :
    ‖1+t‖/(1+z) ≤ Real.exp (-1/12) := by
  have h1z : 0 < 1+z := by linarith
  have hsq := SourceFourierTail.norm_add_one_sq t z ht
  have hcap : (1+z)^2 ≤ (2:ℝ)^2 :=
    pow_le_pow_left₀ h1z.le (by linarith) 2
  have hsub : (1/6)*(1+z)^2 ≤ (11/12)*z := by linarith only [hcap,hz]
  have hnum : ‖1+t‖^2 ≤ (1+z)^2*(1-1/6) := by
    nlinarith only [hsq,hre,hsub]
  have hdiv : (‖1+t‖/(1+z))^2 ≤ 1-1/6 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith only [hnum]
  have hexp : 1-1/6 ≤ (Real.exp (-1/12))^2 := by
    rw [pow_two,← Real.exp_add]
    have h := Real.add_one_le_exp ((-1/12:ℝ)+ -1/12)
    linarith only [h]
  have hsq2 := hdiv.trans hexp
  nlinarith only [hsq2,div_nonneg (norm_nonneg (1+t)) h1z.le,
    (Real.exp_pos (-1/12)).le]

private lemma ratio_budget_78 (z : ℝ) (hz : 7 / 8 ≤ z) (hz1 : z ≤ 1) :
    LiteralDyadicPaths.tiltRatio z 1 ≤ 3 / 5 := by
  unfold LiteralDyadicPaths.tiltRatio
  simp only [pow_one, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hz, hz1]

theorem literal_high_phase (m k : ℕ) (lam theta : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hm : 1024 ≤ m)
    (ht_lo : 1 ≤ theta) (ht_hi : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2 * m)) (Real.exp (-lam)) k theta| ≤
      2 * Real.exp (-(m : ℝ) / 12) := by
  let d := Nat.log 2 m
  let z := Real.exp (-lam)
  let t := centeredPoint z theta
  have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hz78 : 7 / 8 ≤ z := by
    have h1 := Real.add_one_le_exp (-lam)
    linarith only [h1, hl8]
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz0 : 0 < z := by linarith
  have htnorm : ‖t‖ = z := by
    unfold t centeredPoint
    rw [norm_mul, Complex.norm_of_nonneg hz0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have htre : t.re ≤ (13 / 24) * z := by
    unfold t centeredPoint
    have hre_eq : ((z : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)).re = z * Real.cos theta := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre_eq, mul_comm (13 / 24 : ℝ) z]
    exact mul_le_mul_of_nonneg_left
      ((Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) ht_hi ht_lo).trans cos_one_bound) hz0.le
  -- Bound ‖evalC t (numB (2*m))‖ <= 2 * exp(-m/12) * evalR z (numB (2*m))
  have hnorm_poly : ‖SourceFourierTail.evalC t (numB (2 * m))‖ ≤
      2 * Real.exp (-(m : ℝ) / 12) * LiteralDyadicPaths.evalR z (numB (2 * m)) := by
    rw [← LiteralDyadicPaths.paths_eq_numB (d + 1) m hm_lt,
      ← SourceFourierTail.family_source d m]
    let h := m / 2
    let n := m + 1
    let nb := m - h + 1
    let ng := n - nb
    let E := Real.exp (-(m : ℝ) / 12)
    let f := SourceFourierTail.realTerm z d m 0 0
    let g := fun i => ‖SourceFourierTail.complexTerm t d m 0 0 i‖
    have hn : n = nb + ng := by dsimp [n, nb, ng, h]; omega
    have hf (i : ℕ) : 0 ≤ f i := (norm_nonneg _).trans
      (SourceFourierTail.term_plain t z htnorm d m 0 0 i)
    have hplain (i : ℕ) : g i ≤ f i := SourceFourierTail.term_plain t z htnorm d m 0 0 i
    have hgood (i : ℕ) : g (nb + i) ≤ E * f (nb + i) := by
      have hj : m ≤ 2 * (0 + (nb + i)) := by dsimp [nb, h]; omega
      have hdec := unit_high_decay_12 t z htnorm hz78 hz1 htre
      have hdec' : ‖1 + t‖ ≤ Real.exp (-1 / 12) * (1 + z) :=
        (div_le_iff₀ (by linarith : 0 < 1 + z)).mp hdec
      have hterm := SourceFourierTail.term_norm_bound t z htnorm d m 0 0 (nb + i)
        (Real.exp (-1 / 12)) (Real.exp_pos _).le hdec'
      have hexp_good : (Real.exp (-1 / 12)) ^ (2 * (0 + (nb + i)) - 0) ≤ E := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hjm : (m : ℝ) ≤ (2 * (0 + (nb + i)) - 0 : ℕ) := by exact_mod_cast hj
        linarith only [hjm]
      exact hterm.trans (mul_le_mul_of_nonneg_right hexp_good (hf _))
    have hb : (∑ i ∈ range nb, f i) ≤ E * (∑ i ∈ range n, f i) := by
      have h1 := SourceFourierTail.root_bad_le z hz0.le d m 0 0 h (Nat.zero_le _)
        (by dsimp [h]; omega) (by dsimp [h]; omega)
      rw [SourceFourierTail.eval_family_R] at h1
      have hr : (LiteralDyadicPaths.tiltRatio z 1) ^ h ≤ E := by
        have hrb := ratio_budget_78 z hz78 hz1
        have h35 : (3 / 5 : ℝ) ≤ Real.exp (-1 / 2) := by
          have hexp_h : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
            have := (Real.exp_lt_two_add_div_two_sub (x := (1 / 2 : ℝ))
              (by norm_num) (by norm_num)).le
            linarith only [this]
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
          have := inv_anti₀ (Real.exp_pos _) hexp_h
          linarith only [this]
        have hpow := pow_le_pow_left₀ (LiteralDyadicPaths.tiltRatio_nonneg z hz0.le 1)
          (hrb.trans h35) h
        rw [← Real.exp_nat_mul] at hpow
        apply hpow.trans
        apply Real.exp_le_exp.mpr
        have hh : (m : ℝ) / 2 - 1 ≤ (h : ℝ) := by
          dsimp [h]
          have : m ≤ 2 * (m / 2) + 1 := by omega
          have h' : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith only [h']
        have hm_r : (1024 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith only [hh, hm_r]
      exact h1.trans (mul_le_mul_of_nonneg_right hr (sum_nonneg (fun i _ => hf i)))
    have hgSum : (∑ i ∈ range n, g i) ≤ (∑ i ∈ range nb, f i) + E * (∑ i ∈ range n, f i) := by
      have hgn : ∑ i ∈ range n, g i = (∑ i ∈ range nb, g i) + ∑ i ∈ range ng, g (nb + i) := by
        rw [hn, sum_range_add]
      have hfn : ∑ i ∈ range n, f i = (∑ i ∈ range nb, f i) + ∑ i ∈ range ng, f (nb + i) := by
        rw [hn, sum_range_add]
      rw [hgn, hfn]
      have hb' : (∑ i ∈ range nb, g i) ≤ ∑ i ∈ range nb, f i := sum_le_sum (fun i _ => hplain i)
      have hg' : (∑ i ∈ range ng, g (nb + i)) ≤ E * (∑ i ∈ range ng, f (nb + i)) := by
        rw [mul_sum]; exact sum_le_sum (fun i _ => hgood i)
      have hB : 0 ≤ ∑ i ∈ range nb, f i := sum_nonneg (fun i _ => hf i)
      have hE : 0 ≤ E * (∑ i ∈ range nb, f i) := mul_nonneg (Real.exp_pos _).le hB
      linarith only [hb', hg', hE]
    rw [SourceFourierTail.eval_family_C, SourceFourierTail.eval_family_R]
    change ‖∑ i ∈ range n, SourceFourierTail.complexTerm t d m 0 0 i‖ ≤ _
    calc
      _ ≤ ∑ i ∈ range n, g i := norm_sum_le _ _
      _ ≤ (∑ i ∈ range nb, f i) + E * (∑ i ∈ range n, f i) := hgSum
      _ ≤ E * (∑ i ∈ range n, f i) + E * (∑ i ∈ range n, f i) := add_le_add_left hb _
      _ = 2 * E * (∑ i ∈ range n, f i) := by ring
  -- Convert ‖evalC‖ / evalR to |ExactFourier.phase|
  rw [ExactFourier.phase_eval]
  have hmass_eq : ExactFourier.mass (numB (2 * m)) z = LiteralDyadicPaths.evalR z (numB (2 * m)) := by
    unfold ExactFourier.mass LiteralDyadicPaths.evalR
    rfl
  have hmass_pos : 0 < ExactFourier.mass (numB (2 * m)) z := by
    have hP : prefixNumerator m m = numB (2 * m) := by
      rw [prefixNumerator, tailFactor_self, one_mul]
    rw [source_mass_eq, ← hP]
    exact mass_prefix_positive m m le_rfl z hz0.le
  have hceval_eq : (numB (2 * m)).eval₂ (Int.castRingHom ℂ)
      ((z : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) =
      SourceFourierTail.evalC t (numB (2 * m)) := rfl
  rw [hceval_eq, hmass_eq]
  have hnorm_c : ‖Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(k : ℂ) * (theta : ℂ) * Complex.I = ((-(k : ℝ) * theta : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hre_le : |(((LiteralDyadicPaths.evalR z (numB (2 * m)) : ℂ)⁻¹ *
      Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I)) *
      SourceFourierTail.evalC t (numB (2 * m))).re| ≤
      ‖SourceFourierTail.evalC t (numB (2 * m))‖ / LiteralDyadicPaths.evalR z (numB (2 * m)) := by
    calc
      _ ≤ ‖((LiteralDyadicPaths.evalR z (numB (2 * m)) : ℂ)⁻¹ *
            Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I)) *
            SourceFourierTail.evalC t (numB (2 * m))‖ := Complex.abs_re_le_norm _
      _ = ‖SourceFourierTail.evalC t (numB (2 * m))‖ /
            LiteralDyadicPaths.evalR z (numB (2 * m)) := by
        rw [norm_mul, norm_mul, norm_inv, hnorm_c, mul_one,
          Complex.norm_of_nonneg (by rw [← hmass_eq]; exact hmass_pos.le),
          inv_mul_eq_div]
  have hdiv_le : ‖SourceFourierTail.evalC t (numB (2 * m))‖ /
      LiteralDyadicPaths.evalR z (numB (2 * m)) ≤ 2 * Real.exp (-(m : ℝ) / 12) := by
    rw [div_le_iff₀ (by rw [← hmass_eq]; exact hmass_pos)]
    exact hnorm_poly
  exact hre_le.trans hdiv_le

/-- Remove the box-specific upper variance from high-tail transport.
The already audited global bound V <= 2m/lam suffices. -/
theorem normalized_scale_upper (m : ℕ) (lam theta : ℝ)
    (hl : 0 < lam) (ht : 0 ≤ theta) :
    Real.sqrt ((m:ℝ)*lam)*(theta*Real.sqrt (V m lam)) ≤ (3/2)*(m:ℝ)*theta := by
  have hupper := variance_small_upper m lam hl
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hupper)
    (Real.sqrt_nonneg ((m:ℝ)*lam))
  have he : Real.sqrt ((m:ℝ)*lam)*Real.sqrt (2*(m:ℝ)/lam) =
      Real.sqrt (2*(m:ℝ)^2) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (m:ℝ)*lam)]
    congr 1
    field_simp [hl.ne']
  rw [he] at h
  have h2 : Real.sqrt (2*(m:ℝ)^2) ≤ (3/2)*(m:ℝ) := by
    calc
      _ ≤ Real.sqrt (((3/2:ℝ)*(m:ℝ))^2) :=
        Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (m:ℝ)])
      _ = _ := Real.sqrt_sq (by positivity)
  have h3 := mul_le_mul_of_nonneg_right (h.trans h2) ht
  nlinarith only [h3]

/-- Exact normalized middle-tail exponent used by #418. -/
theorem normalized_middle_tail (m k : ℕ) (lam theta : ℝ)
    (hl : 0 < lam) (hN : 128 ≤ (m:ℝ)*lam)
    (ht_lo : 2*lam ≤ theta) (ht_hi : theta ≤ 1) :
    |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta| ≤
      Real.exp (-(Real.sqrt ((m:ℝ)*lam)/25)*(theta*Real.sqrt (V m lam))) := by
  have h := normalized_scale_upper m lam theta hl (by linarith)
  apply (literal_middle_phase m k lam theta hl hN ht_lo ht_hi).trans
  apply Real.exp_le_exp.mpr
  linarith only [h]

/-- Exact normalized high-tail exponent used by #418. -/
theorem normalized_high_tail (m k : ℕ) (lam theta : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hN : 128 ≤ (m:ℝ)*lam)
    (ht_lo : 1 ≤ theta) (ht_hi : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta| ≤
      2*Real.exp (-(Real.sqrt ((m:ℝ)*lam)/80)*(theta*Real.sqrt (V m lam))) := by
  have hm : 1024 ≤ m := by
    have h := mul_le_mul_of_nonneg_left hl8 (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
    have h' : (1024:ℝ) ≤ (m:ℝ) := by linarith only [h,hN]
    exact_mod_cast h'
  have h := normalized_scale_upper m lam theta hl (by linarith)
  have ht : theta ≤ 4 := ht_hi.trans Real.pi_lt_four.le
  have hm4 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  apply (literal_high_phase m k lam theta hl hl8 hm ht_lo ht_hi).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith only [h,hm4,(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))]

/-- Finite-interval antiderivative suffices for the checker tail.
Dropping the nonnegative upper-endpoint payment avoids an improper
integral or a separate polynomial/exponential integrability proof. -/
def exponentialTail2 (c a : ℝ) : ℝ :=
  Real.exp (-c*a)*(a^2/c+2*a/c^2+2/c^3)

theorem exponential_tail2_interval (c a b : ℝ) (hc : 0 < c)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in a..b,s^2*Real.exp (-c*s)) ≤ exponentialTail2 c a := by
  let F : ℝ → ℝ := fun s => -exponentialTail2 c s
  have hd : ∀ s, HasDerivAt F (s^2*Real.exp (-c*s)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => -c*x) (-c*1) s :=
      (hasDerivAt_id s).const_mul (-c)
    have h2 := (Real.hasDerivAt_exp (-c*s)).comp s h1
    have h3 := (((hasDerivAt_pow 2 s).div_const c).add
      (((hasDerivAt_id s).const_mul 2).div_const (c^2))).add
      (hasDerivAt_const s (2/c^3:ℝ))
    exact ((h2.mul h3).neg).congr_deriv (by
      simp only [Function.comp_apply,Pi.add_apply,id_eq]
      rw [show -c*s= -(c*s) by ring]
      field_simp [hc.ne']
      ring)
  have hi : IntervalIntegrable (fun s : ℝ => s^2*Real.exp (-c*s)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) hi
  rw [he]
  have hb : 0 ≤ exponentialTail2 c b := by
    unfold exponentialTail2
    have : 0 ≤ b := ha.trans hab
    positivity
  dsimp [F]
  linarith only [hb]


/-- Literal absolute curvature integrand after s=theta sqrt V. -/
def normalizedTailIntegrand (m k : ℕ) (lam s : ℝ) : ℝ :=
  2*V m lam*(1-Real.cos (s/Real.sqrt (V m lam)))*
    |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k
      (s/Real.sqrt (V m lam))|

private lemma normalizedTail_continuous (m k : ℕ) (lam : ℝ) :
    Continuous (normalizedTailIntegrand m k lam) := by
  have h : Continuous (fun s : ℝ => s/Real.sqrt (V m lam)) :=
    continuous_id.div_const _
  have h1 := (ExactFourier.phase_continuous (numB (2*m)) (Real.exp (-lam)) k).comp h
  unfold normalizedTailIntegrand
  exact (continuous_const.mul
    (continuous_const.sub (Real.continuous_cos.comp h))).mul h1.abs

private lemma normalized_multiplier_le (v s : ℝ) (hv : 0 < v) :
    2*v*(1-Real.cos (s/Real.sqrt v)) ≤ s^2 := by
  have hcos := Real.one_sub_sq_div_two_le_cos (x := s/Real.sqrt v)
  have hh := mul_le_mul_of_nonneg_left
    (show 2*(1-Real.cos (s/Real.sqrt v)) ≤ (s/Real.sqrt v)^2 by
      linarith only [hcos]) hv.le
  have he : v*(s/Real.sqrt v)^2 = s^2 := by
    rw [div_pow,Real.sq_sqrt hv.le]
    field_simp [hv.ne']
  nlinarith only [hh,he]

/-- Integrate a genuine normalized source subarc using the finite
antiderivative with an outward lower endpoint. -/
private theorem normalized_arc_payment (m k : ℕ) (lam a l u c L : ℝ)
    (hv : 0 < V m lam) (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u)
    (hc : 0 < c) (hL : 0 ≤ L)
    (hp : ∀ s ∈ Icc l u,
      |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k
        (s/Real.sqrt (V m lam))| ≤ L*Real.exp (-c*s)) :
    (∫ s in l..u,normalizedTailIntegrand m k lam s) ≤ L*exponentialTail2 c a := by
  let g : ℝ → ℝ := fun s => s^2*Real.exp (-c*s)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmain : (∫ s in l..u,normalizedTailIntegrand m k lam s) ≤
      ∫ s in l..u,L*g s := by
    apply intervalIntegral.integral_mono_on hlu
      ((normalizedTail_continuous m k lam).intervalIntegrable _ _)
      ((continuous_const.mul hg).intervalIntegrable _ _)
    intro s hs
    have h1 := mul_le_mul_of_nonneg_right
      (normalized_multiplier_le (V m lam) s hv)
      (abs_nonneg (ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k
        (s/Real.sqrt (V m lam))))
    have h2 := mul_le_mul_of_nonneg_left (hp s hs) (sq_nonneg s)
    dsimp [normalizedTailIntegrand,g]
    nlinarith only [h1,h2]
  rw [intervalIntegral.integral_const_mul] at hmain
  have hnn : 0 ≤ ∫ s in a..l,g s :=
    intervalIntegral.integral_nonneg hal (fun s _ => by dsimp [g]; positivity)
  have hadj : (∫ s in a..l,g s)+(∫ s in l..u,g s)=∫ s in a..u,g s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a l) (hg.intervalIntegrable l u)
  have htail : (∫ s in a..u,g s) ≤ exponentialTail2 c a :=
    exponential_tail2_interval c a u hc ha (hal.trans hlu)
  have hpay : (∫ s in l..u,g s) ≤ exponentialTail2 c a := by
    linarith only [hnn,hadj,htail]
  exact hmain.trans (mul_le_mul_of_nonneg_left hpay hL)

private lemma variance_pos (m : ℕ) (lam : ℝ) (hl : 0 < lam)
    (hl8 : lam ≤ 1/8) (hN : 128 ≤ (m:ℝ)*lam) : 0 < V m lam := by
  have hm : 0 < (m:ℝ) := by
    by_contra hn
    push Not at hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn hl.le
    linarith only [h,hN]
  exact lt_of_lt_of_le (by positivity : 0 < (23/20:ℝ)*(m:ℝ)/lam)
    (variance_small_lower_eighth m lam hl hl8 hN)

/-- Both checker high-tail payments on the actual source. Only outward
lower enclosures of lambda sqrt(V) and sqrt(N) are required. -/
theorem normalized_high_arcs_payment (m k : ℕ) (lam A C : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hN : 128 ≤ (m:ℝ)*lam)
    (hA0 : 0 ≤ A) (hA : A ≤ lam*Real.sqrt (V m lam))
    (hC0 : 0 < C) (hC : C ≤ Real.sqrt ((m:ℝ)*lam)) :
    (∫ s in (2*lam*Real.sqrt (V m lam))..(Real.sqrt (V m lam)),
      normalizedTailIntegrand m k lam s)+
    (∫ s in (Real.sqrt (V m lam))..(Real.pi*Real.sqrt (V m lam)),
      normalizedTailIntegrand m k lam s) ≤
      exponentialTail2 (C/25) (2*A)+2*exponentialTail2 (C/80) (8*A) := by
  let R := Real.sqrt (V m lam)
  have hv := variance_pos m lam hl hl8 hN
  have hr : 0 < R := Real.sqrt_pos.2 hv
  change A ≤ lam*R at hA
  have hA2 : 2*A ≤ 2*lam*R := by linarith only [hA]
  have hA8 : 8*A ≤ R := by
    have h := mul_le_mul_of_nonneg_right hl8 hr.le
    linarith only [hA,h]
  have hmid : 2*lam*R ≤ R := by
    have h := mul_le_mul_of_nonneg_right hl8 hr.le
    linarith only [h,hr]
  have hhi : R ≤ Real.pi*R := by
    have h := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three]) hr.le
    simpa only [one_mul] using h
  have p1 := normalized_arc_payment m k lam (2*A) (2*lam*R) R (C/25) 1
    hv (by positivity) hA2 hmid (by positivity) (by norm_num)
    (by
      intro s hs
      have hsl : 2*lam ≤ s/R := (le_div_iff₀ hr).2 hs.1
      have hsu : s/R ≤ 1 := (div_le_iff₀ hr).2 (by simpa using hs.2)
      have hs0 : 0 ≤ s := (show 0 ≤ 2*lam*R by positivity).trans hs.1
      have h := normalized_middle_tail m k lam (s/R) hl hN hsl hsu
      have he : (s/R)*Real.sqrt (V m lam) = s := by
        change s/R*R=s
        field_simp [hr.ne']
      rw [he] at h
      have hc := mul_le_mul_of_nonneg_right hC hs0
      have h' : Real.exp (-(Real.sqrt ((m:ℝ)*lam)/25)*s) ≤
          Real.exp (-(C/25)*s) := Real.exp_le_exp.mpr (by linarith only [hc])
      simpa only [one_mul] using h.trans h')
  have p2 := normalized_arc_payment m k lam (8*A) R (Real.pi*R) (C/80) 2
    hv (by positivity) hA8 hhi (by positivity) (by norm_num)
    (by
      intro s hs
      have hsl : 1 ≤ s/R := (le_div_iff₀ hr).2 (by simpa using hs.1)
      have hsu : s/R ≤ Real.pi := (div_le_iff₀ hr).2 hs.2
      have hs0 : 0 ≤ s := hr.le.trans hs.1
      have h := normalized_high_tail m k lam (s/R) hl hl8 hN hsl hsu
      have he : (s/R)*Real.sqrt (V m lam) = s := by
        change s/R*R=s
        field_simp [hr.ne']
      rw [he] at h
      have hc := mul_le_mul_of_nonneg_right hC hs0
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hc])) (by norm_num)))
  simpa only [R,one_mul] using add_le_add p1 p2

/-- Exact change of variables for original absolute Fourier loss. -/
theorem normalized_tail_substitution (m k : ℕ) (lam a b : ℝ)
    (hv : 0 < V m lam) :
    (V m lam)^((3:ℝ)/2)*
      (∫ theta in a..b,2*(1-Real.cos theta)*
        |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta|) =
    ∫ s in (Real.sqrt (V m lam)*a)..(Real.sqrt (V m lam)*b),
      normalizedTailIntegrand m k lam s := by
  let R := Real.sqrt (V m lam)
  have hr : 0 < R := Real.sqrt_pos.2 hv
  have hcomp := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
    (c := R) (normalizedTailIntegrand m k lam)
  have hinv : (∫ s in (R*a)..(R*b),normalizedTailIntegrand m k lam s) =
      R*∫ theta in a..b,normalizedTailIntegrand m k lam (R*theta) := by
    rw [hcomp hr.ne',smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have hpow : (V m lam)^((3:ℝ)/2) = V m lam*R := by
    dsimp [R]
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hv,Real.rpow_one,← Real.sqrt_eq_rpow]
  change _ = ∫ s in (R*a)..(R*b),normalizedTailIntegrand m k lam s
  rw [hinv,hpow,mul_comm (V m lam) R,mul_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  have he : (R*theta)/Real.sqrt (V m lam) = theta := by
    change R*theta/R=theta
    field_simp [hr.ne']
  unfold normalizedTailIntegrand
  dsimp only
  rw [he]
  ring

/-- Original-source high-frequency integral in the exact format
needed by the signed curvature margin. -/
theorem literal_high_integral_payment (m k : ℕ) (lam A C : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hN : 128 ≤ (m:ℝ)*lam)
    (hA0 : 0 ≤ A) (hA : A ≤ lam*Real.sqrt (V m lam))
    (hC0 : 0 < C) (hC : C ≤ Real.sqrt ((m:ℝ)*lam)) :
    (V m lam)^((3:ℝ)/2)*
      (∫ theta in (2*lam)..Real.pi,2*(1-Real.cos theta)*
        |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta|) ≤
      exponentialTail2 (C/25) (2*A)+2*exponentialTail2 (C/80) (8*A) := by
  have hv := variance_pos m lam hl hl8 hN
  let f : ℝ → ℝ := fun theta => 2*(1-Real.cos theta)*
    |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta|
  have hf : Continuous f := by
    dsimp [f]
    exact (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
      (ExactFourier.phase_continuous (numB (2*m)) (Real.exp (-lam)) k).abs
  have hs : (∫ theta in (2*lam)..1,f theta)+(∫ theta in (1:ℝ)..Real.pi,f theta)=
      ∫ theta in (2*lam)..Real.pi,f theta :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (2*lam) 1) (hf.intervalIntegrable 1 Real.pi)
  change (V m lam)^((3:ℝ)/2)*(∫ theta in (2*lam)..Real.pi,f theta) ≤ _
  rw [← hs,mul_add]
  dsimp [f]
  rw [normalized_tail_substitution m k lam (2*lam) 1 hv,
    normalized_tail_substitution m k lam 1 Real.pi hv,
    mul_one,show Real.sqrt (V m lam)*(2*lam)=2*lam*Real.sqrt (V m lam) by ring,
    mul_comm (Real.sqrt (V m lam)) Real.pi]
  exact normalized_high_arcs_payment m k lam A C hl hl8 hN hA0 hA hC0 hC


end

#print axioms literal_middle_phase
#print axioms literal_high_phase
#print axioms normalized_middle_tail
#print axioms normalized_high_tail
#print axioms exponential_tail2_interval
#print axioms normalized_high_arcs_payment
#print axioms literal_high_integral_payment

end Swarm.BBFM7.LiteralHighTail128
