import Swarm.Contributions.BBFM7ModerateCellSoundness
import Swarm.Contributions.BBFM7SourceFourierTail

/-!
Soundness of the exterior Fourier tail bounds (`[a, 1]` dyadic slabs via `slabTail`
and `[1, π]` high-arc bound via `volume c0 vu M + volume v0 vu M`) for the
moderate-tilt ledger `SingleGeometricLedger`.
-/

open Polynomial Finset BinaryResearch MeasureTheory
open scoped BigOperators Interval

namespace Swarm.BBFM7.ModerateExteriorTail

open Swarm.BBFM7.SingleGeometricLedger
open Swarm.BBFM7.ModerateRationalBounds
open Swarm.BBFM7.ModerateCellSoundness
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss
open Swarm.BBFM7.SourcePathKernel.JointFourier
open Swarm.BBFM7.DenominatorDeletion
open Swarm.BBFM7.DeterministicModerateSource
open Swarm.BBFM7.LiteralDyadicPaths
open Swarm.BBFM7.SourceFourierTail

noncomputable section

lemma two_mul_one_sub_cos_nonneg (theta : ℝ) : 0 ≤ 2 * (1 - Real.cos theta) := by
  linarith [Real.cos_le_one theta]

lemma two_mul_one_sub_cos_le_sq (theta : ℝ) : 2 * (1 - Real.cos theta) ≤ theta ^ 2 := by
  have h1 : 1 - Real.cos theta = 2 * (Real.sin (theta / 2)) ^ 2 := by
    have hc := Real.cos_two_mul (theta / 2)
    rw [show 2 * (theta / 2) = theta by ring] at hc
    have hsc := Real.sin_sq_add_cos_sq (theta / 2)
    nlinarith
  have h2 : |Real.sin (theta / 2)| ≤ |theta / 2| := Real.abs_sin_le_abs
  have h3 : (Real.sin (theta / 2)) ^ 2 ≤ (theta / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (theta / 2)), ← sq_abs (theta / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith

lemma jointPhase_continuous (d m : ℕ) (hm : m < 2 ^ (d + 1)) (z : ℝ) (hz : 0 ≤ z) (k : ℕ) :
    Continuous (fun theta : ℝ => jointPhase (d + 1) m z k theta) := by
  have heq : (fun theta : ℝ => jointPhase (d + 1) m z k theta) =
      (fun theta : ℝ => ExactFourier.phase (numB (2 * m)) z k theta) := by
    funext theta
    exact jointPhase_eq (d + 1) m hm z hz k theta
  rw [heq]
  unfold ExactFourier.phase
  refine continuous_finsetSum _ (fun j _ => ?_)
  refine continuous_const.mul ?_
  exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

lemma jointPhase_abs_le_exp_reserve (m M d k : ℕ) (lo z theta a : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hd : 9 ≤ d + 1)
    (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (ht : 0 ≤ theta) (hta : theta ≤ a) :
    |jointPhase (d + 1) m z k theta| ≤
      Real.exp (-(m : ℝ) * DeterministicModerateSource.reserve M lo a * theta ^ 2) := by
  have hz : 0 ≤ z := hlo.trans hlz
  set E : ℝ := Real.exp (-(m : ℝ) * DeterministicModerateSource.reserve M lo a * theta ^ 2)
  have hpt : ∀ lag : ℕ → ℕ, CenteredBits.CapOK (d + 1) m lag →
      |(centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) lag).re| ≤ E := by
    intro lag hcap
    have hnorm := actual_modulus_allpath m M d lo z theta a hM hm hd hlo hlz hz1 ht hta lag hcap
    have hcf : ‖centerFactor k theta‖ = 1 := by
      unfold centerFactor
      rw [show -(k : ℂ) * (theta : ℂ) * Complex.I = ((-(k : ℝ) * theta : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    calc
      |(centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) lag).re|
        ≤ ‖centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) lag‖ :=
          Complex.abs_re_le_norm _
      _ = ‖centerFactor k theta‖ * ‖charProduct (d + 1) m z (centeredPoint z theta) lag‖ :=
          norm_mul _ _
      _ = ‖charProduct (d + 1) m z (centeredPoint z theta) lag‖ := by rw [hcf, one_mul]
      _ ≤ E := hnorm
  have hupper : jointPhase (d + 1) m z k theta ≤ E := by
    unfold jointPhase
    have h := CenteredBits.joint_mono_cap (d + 1) m m 0 le_rfl z hz
      (fun l => (centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) l).re)
      (fun _ => E) (fun l hl => (le_abs_self _).trans (hpt l hl))
    rw [joint_const (d + 1) m m 0 le_rfl z hz] at h
    exact h
  have hlower : -E ≤ jointPhase (d + 1) m z k theta := by
    unfold jointPhase
    have h := CenteredBits.joint_mono_cap (d + 1) m m 0 le_rfl z hz
      (fun _ => -E)
      (fun l => (centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) l).re)
      (fun l hl => by
        linarith [neg_abs_le (centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) l).re, hpt l hl])
    rw [joint_const (d + 1) m m 0 le_rfl z hz] at h
    exact h
  exact abs_le.mpr ⟨hlower, hupper⟩

lemma change_of_var_gauss_integral (V d a b : ℝ) (hV : 0 < V) :
    V ^ ((3 : ℝ) / 2) * ∫ theta in a..b, theta ^ 2 * Real.exp (-d * (V * theta ^ 2)) =
      ∫ u in (Real.sqrt V * a)..(Real.sqrt V * b), u ^ 2 * Real.exp (-d * u ^ 2) := by
  have hsub := intervalIntegral.mul_integral_comp_mul_left
    (f := fun u : ℝ => u ^ 2 * Real.exp (-d * u ^ 2)) (a := a) (b := b) (c := Real.sqrt V)
  have hV32 : V ^ ((3 : ℝ) / 2) = Real.sqrt V * (Real.sqrt V) ^ 2 := by
    have hsq : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV.le
    rw [hsq, Real.sqrt_eq_rpow]
    rw [show V ^ ((3 : ℝ) / 2) = V ^ ((1 : ℝ) / 2 + 1) by norm_num, Real.rpow_add hV, Real.rpow_one]
  rw [hV32, mul_assoc, ← intervalIntegral.integral_const_mul, ← hsub]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  dsimp only
  have hsq : (Real.sqrt V * theta) ^ 2 = V * theta ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV.le]
  rw [hsq, Real.sq_sqrt hV.le]
  ring

/-- Soundness of the dyadic exterior slab tail `slabTail M vl vu (rows lo hi) fuel t`. -/
theorem slabTail_integral_le (lo hi vl vu : ℚ) (M m d k fuel : ℕ) (t val : ℚ) (z V : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hd : 9 ≤ d + 1) (hmd : m < 2 ^ (d + 1))
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : (rows lo hi).all rowGood = true)
    (hvl : 0 < vl) (hvu : 0 < vu)
    (hVl : (vl : ℝ) * (m : ℝ) ≤ V) (hVu : V ≤ (vu : ℝ) * (m : ℝ))
    (ht0 : (0 : ℚ) ≤ t)
    (hslab : slabTail M vl vu (rows lo hi) fuel t = some val) :
    V ^ ((3 : ℝ) / 2) *
      ∫ theta in (min (t : ℝ) 1)..(1 : ℝ),
        2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤ (val : ℝ) := by
  have hz0 : 0 ≤ z := hlo.le.trans hlz
  have hz1 : z ≤ 1 := hzh.trans hhi
  have hm0 : 0 < m := lt_of_lt_of_le (by omega) hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hvlR : (0 : ℝ) < (vl : ℝ) := by exact_mod_cast hvl
  have hvuR : (0 : ℝ) < (vu : ℝ) := by exact_mod_cast hvu
  have hVpos : 0 < V := lt_of_lt_of_le (mul_pos hvlR hmR) hVl
  have hcont_phase : Continuous (fun theta : ℝ =>
      2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta|) :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
      (continuous_abs.comp (jointPhase_continuous d m hmd z hz0 k))
  induction fuel generalizing t val with
  | zero =>
    unfold slabTail at hslab
    split_ifs at hslab with h1
    · injection hslab with hval
      subst hval
      have h1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
      rw [min_eq_right h1R, intervalIntegral.integral_same, mul_zero]
      simp
  | succ fuel ih =>
    unfold slabTail at hslab
    split_ifs at hslab with h1
    · injection hslab with hval
      subst hval
      have h1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
      rw [min_eq_right h1R, intervalIntegral.integral_same, mul_zero]
      simp
    · have h1lt : t < 1 := lt_of_not_ge h1
      have h1R : (t : ℝ) < 1 := by exact_mod_cast h1lt
      rw [min_eq_left h1R.le]
      dsimp only at hslab
      set y : ℚ := min (2 * t) 1
      set dd : ℚ := damp M y vu (rows lo hi)
      set bb : ℚ := t * sl (vl * (M : ℚ))
      split_ifs at hslab with hcond
      · cases hrest : slabTail M vl vu (rows lo hi) fuel y with
        | none =>
          rw [hrest] at hslab; simp at hslab
        | some rest =>
          rw [hrest] at hslab
          change some (gaussianTail dd bb + rest) = some val at hslab
          injection hslab with hval
          subst hval
          have hy0 : (0 : ℚ) ≤ y := le_min (by linarith) (by norm_num)
          have hty : (t : ℝ) ≤ (y : ℝ) := by
            have : t ≤ y := le_min (by linarith) h1lt.le
            exact_mod_cast this
          have hy1 : (y : ℝ) ≤ 1 := by
            have : y ≤ 1 := min_le_right _ _
            exact_mod_cast this
          have hih := ih y rest hy0 hrest
          rw [min_eq_left hy1] at hih
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hcont_phase.intervalIntegrable (μ := MeasureTheory.volume) (t : ℝ) (y : ℝ))
            (hcont_phase.intervalIntegrable (μ := MeasureTheory.volume) (y : ℝ) 1)
          rw [← hsplit, mul_add]
          push_cast
          -- Bound the `[t, y]` slab by `gaussianTail dd bb`
          have hslab_piece :
              V ^ ((3 : ℝ) / 2) *
                ∫ theta in (t : ℝ)..(y : ℝ),
                  2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤
                (gaussianTail dd bb : ℝ) := by
            have hraw := rawReserve_le_reserve lo hi y M hM hlo (hlz.trans hzh) hhi hgood
            have hdd_le : (dd : ℝ) ≤ (rawReserve M y (rows lo hi) : ℝ) / (vu : ℝ) := by
              have h := down_le_real (rawReserve M y (rows lo hi) / vu)
              simpa [dd, damp] using h
            have hrate : (dd : ℝ) * V ≤
                (m : ℝ) * DeterministicModerateSource.reserve M (lo : ℝ) (y : ℝ) := by
              have h1' : (dd : ℝ) * V ≤ ((rawReserve M y (rows lo hi) : ℝ) / (vu : ℝ)) * ((vu : ℝ) * (m : ℝ)) :=
                mul_le_mul hdd_le hVu hVpos.le (by
                  have hdd0 : (0 : ℝ) < (dd : ℝ) := by exact_mod_cast hcond.1
                  exact hdd0.le.trans hdd_le)
              have h2' : ((rawReserve M y (rows lo hi) : ℝ) / (vu : ℝ)) * ((vu : ℝ) * (m : ℝ)) =
                  (m : ℝ) * (rawReserve M y (rows lo hi) : ℝ) := by
                field_simp [hvuR.ne']
              have h3' : (m : ℝ) * (rawReserve M y (rows lo hi) : ℝ) ≤
                  (m : ℝ) * DeterministicModerateSource.reserve M (lo : ℝ) (y : ℝ) :=
                mul_le_mul_of_nonneg_left hraw hmR.le
              linarith
            have hpt : ∀ theta ∈ Set.uIcc (t : ℝ) (y : ℝ),
                2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤
                  theta ^ 2 * Real.exp (-(dd : ℝ) * (V * theta ^ 2)) := by
              intro theta htheta
              rw [Set.uIcc_of_le hty] at htheta
              have ht0R : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
              have hth0 : 0 ≤ theta := ht0R.trans htheta.1
              have hph := jointPhase_abs_le_exp_reserve m M d k (lo : ℝ) z theta (y : ℝ)
                hM hm hd hlo.le hlz hz1 hth0 htheta.2
              have hexp : Real.exp (-(m : ℝ) * DeterministicModerateSource.reserve M (lo : ℝ) (y : ℝ) * theta ^ 2) ≤
                  Real.exp (-(dd : ℝ) * (V * theta ^ 2)) := by
                apply Real.exp_le_exp.mpr
                have := mul_le_mul_of_nonneg_right hrate (sq_nonneg theta)
                linarith
              calc
                2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta|
                  ≤ theta ^ 2 * Real.exp (-(m : ℝ) * DeterministicModerateSource.reserve M (lo : ℝ) (y : ℝ) * theta ^ 2) :=
                    mul_le_mul (two_mul_one_sub_cos_le_sq theta) hph (abs_nonneg _) (sq_nonneg _)
                _ ≤ theta ^ 2 * Real.exp (-(dd : ℝ) * (V * theta ^ 2)) :=
                    mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
            have hcont_rhs : Continuous (fun theta : ℝ => theta ^ 2 * Real.exp (-(dd : ℝ) * (V * theta ^ 2))) :=
              (continuous_pow 2).mul (Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.mul (continuous_pow 2))))
            have hint_le : ∫ theta in (t : ℝ)..(y : ℝ),
                  2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤
                ∫ theta in (t : ℝ)..(y : ℝ), theta ^ 2 * Real.exp (-(dd : ℝ) * (V * theta ^ 2)) :=
              intervalIntegral.integral_mono_on hty
                (hcont_phase.intervalIntegrable (μ := MeasureTheory.volume) _ _)
                (hcont_rhs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
                (fun theta htheta => hpt theta (by rwa [Set.uIcc_of_le hty]))
            have hbb_le : (bb : ℝ) ≤ Real.sqrt V * (t : ℝ) := by
              have hsl : (sl (vl * (M : ℚ)) : ℝ) ≤ Real.sqrt ((vl : ℝ) * (M : ℝ)) := by
                have h := sl_le_sqrt (vl * (M : ℚ)) (by positivity)
                push_cast at h; exact h
              have hVM : (vl : ℝ) * (M : ℝ) ≤ V := by
                have hMm : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
                exact (mul_le_mul_of_nonneg_left hMm hvlR.le).trans hVl
              have hrt : (sl (vl * (M : ℚ)) : ℝ) ≤ Real.sqrt V := hsl.trans (Real.sqrt_le_sqrt hVM)
              have ht0R : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
              dsimp [bb]; push_cast
              rw [mul_comm (Real.sqrt V) (t : ℝ)]
              exact mul_le_mul_of_nonneg_left hrt ht0R
            have hty_scaled : Real.sqrt V * (t : ℝ) ≤ Real.sqrt V * (y : ℝ) :=
              mul_le_mul_of_nonneg_left hty (Real.sqrt_nonneg _)
            calc
              V ^ ((3 : ℝ) / 2) *
                  ∫ theta in (t : ℝ)..(y : ℝ),
                    2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta|
                ≤ V ^ ((3 : ℝ) / 2) *
                    ∫ theta in (t : ℝ)..(y : ℝ), theta ^ 2 * Real.exp (-(dd : ℝ) * (V * theta ^ 2)) :=
                  mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hVpos.le _)
              _ = ∫ u in (Real.sqrt V * (t : ℝ))..(Real.sqrt V * (y : ℝ)),
                    u ^ 2 * Real.exp (-(dd : ℝ) * u ^ 2) :=
                  change_of_var_gauss_integral V (dd : ℝ) (t : ℝ) (y : ℝ) hVpos
              _ ≤ (gaussianTail dd bb : ℝ) :=
                  intervalIntegral_gauss_tail_le dd bb hcond.1 hcond.2
                    (Real.sqrt V * (t : ℝ)) (Real.sqrt V * (y : ℝ)) hbb_le hty_scaled
          linarith

/-! ### High-arc `[1, π]` bound -/

lemma sin_half_ge_23_48 (theta : ℝ) (ht1 : 1 ≤ theta) (htpi : theta ≤ Real.pi) :
    (23 / 48 : ℝ) ≤ Real.sin (theta / 2) := by
  have h1 : (23 / 48 : ℝ) < Real.sin (1 / 2 : ℝ) := by
    have h := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
    linarith
  have h2 : Real.sin (1 / 2 : ℝ) ≤ Real.sin (theta / 2) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_gt_three]
    · linarith
    · linarith
  linarith

lemma norm_one_add_centeredPoint_sq (z theta : ℝ) :
    ‖(1 : ℂ) + centeredPoint z theta‖ ^ 2 = (1 + z) ^ 2 - 2 * z * (1 - Real.cos theta) := by
  unfold centeredPoint
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, add_zero]
  calc
    (1 + z * Real.cos theta) * (1 + z * Real.cos theta) +
        z * Real.sin theta * (z * Real.sin theta)
      = 1 + 2 * z * Real.cos theta + z ^ 2 * (Real.sin theta ^ 2 + Real.cos theta ^ 2) := by ring
    _ = 1 + 2 * z * Real.cos theta + z ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = (1 + z) ^ 2 - 2 * z * (1 - Real.cos theta) := by ring

/-- Unconditional high-arc `[1, π]` pointwise bound matching `c0` and `v0` in `marginData`. -/
theorem high_arc_phase_abs_le (lo hi : ℚ) (M m d k : ℕ) (z theta : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hmd : m < 2 ^ (d + 1))
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : (rows lo hi).all rowGood = true)
    (ht1 : 1 ≤ theta) (htpi : theta ≤ Real.pi) :
    let v0 : ℚ := ((rows lo hi).headD default).v
    let c0 : ℚ := 2 * (1 - 2 / (M : ℚ)) * v0 * (23 / 48 : ℚ) ^ 2
    |jointPhase (d + 1) m z k theta| ≤
      Real.exp (-(c0 : ℝ) * (m : ℝ)) + Real.exp (-(v0 : ℝ) * (m : ℝ)) := by
  intro v0 c0
  have hz0 : 0 < z := lt_of_lt_of_le hlo hlz
  have hgood0 : rowGood (row lo hi 0) = true :=
    List.all_eq_true.mp hgood _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by norm_num), rfl⟩)
  have hv0_eq : v0 = (row lo hi 0).v := rfl
  have henc0 := row_enclosure lo hi z 0 hlo hlz hzh hhi hgood0
  have hv0_le : (v0 : ℝ) ≤ z / (1 + z) ^ 2 := by
    rw [hv0_eq]
    have h1 := henc0.2.2.2.2.2.2.1
    have hvar : RetainedFourier.variance (RetainedFourier.GoodPath.probability (levelTilt 0 z)) =
        z / (1 + z) ^ 2 := by
      rw [levelTilt_eq_pow, pow_zero, pow_one]
      unfold RetainedFourier.variance RetainedFourier.GoodPath.probability
      field_simp [show 1 + z ≠ 0 by positivity]
      ring
    linarith
  have hv0_nn : (0 : ℝ) ≤ (v0 : ℝ) := by
    rw [hv0_eq]
    simp only [rowGood, decide_eq_true_eq] at hgood0
    exact_mod_cast hgood0.2.2.2.2.2.2.2.1
  have hc0_le : (c0 : ℝ) ≤ 2 * (v0 : ℝ) * (23 / 48 : ℝ) ^ 2 := by
    have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc0_eq : (c0 : ℝ) = 2 * (1 - 2 / (M : ℝ)) * (v0 : ℝ) * (23 / 48 : ℝ) ^ 2 := by
      dsimp [c0]; push_cast; ring
    rw [hc0_eq]
    have hsub : 1 - 2 / (M : ℝ) ≤ 1 := by
      have : 0 ≤ 2 / (M : ℝ) := by positivity
      linarith
    have hv23 : 0 ≤ 2 * (v0 : ℝ) * (23 / 48 : ℝ) ^ 2 := by positivity
    nlinarith
  -- Abstract v0R and c0R so downstream tactics do not unfold rational expressions
  set v0R : ℝ := (v0 : ℝ)
  set c0R : ℝ := (c0 : ℝ)
  -- Express jointPhase in terms of evalC / evalR of numB (2*m) = family d m 0 0
  rw [jointPhase_eq (d + 1) m hmd z hz0.le k theta]
  have hmass_pos : 0 < evalR z (numB (2 * m)) := by
    have hP : prefixNumerator m m = numB (2 * m) := by
      rw [prefixNumerator, tailFactor_self, one_mul]
    have hpos := mass_prefix_positive m m le_rfl z hz0.le
    rw [hP] at hpos
    exact hpos
  have hphase_le : |ExactFourier.phase (numB (2 * m)) z k theta| ≤
      ‖SourceFourierTail.evalC (centeredPoint z theta) (numB (2 * m))‖ / evalR z (numB (2 * m)) := by
    rw [ExactFourier.phase_eval]
    have hcf : ‖Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(k : ℂ) * (theta : ℂ) * Complex.I = ((-(k : ℝ) * theta : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hm_eq : ExactFourier.mass (numB (2 * m)) z = evalR z (numB (2 * m)) := rfl
    have hev : Polynomial.eval₂ (Int.castRingHom ℂ) ((z : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)) (numB (2 * m)) =
        SourceFourierTail.evalC (centeredPoint z theta) (numB (2 * m)) := rfl
    rw [hm_eq, hev, div_eq_inv_mul]
    calc
      |(((evalR z (numB (2 * m)) : ℂ))⁻¹ * Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I) *
          SourceFourierTail.evalC (centeredPoint z theta) (numB (2 * m))).re|
        ≤ ‖((evalR z (numB (2 * m)) : ℂ))⁻¹ * Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I) *
            SourceFourierTail.evalC (centeredPoint z theta) (numB (2 * m))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖((evalR z (numB (2 * m)) : ℂ))⁻¹‖ * ‖Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I)‖ *
            ‖SourceFourierTail.evalC (centeredPoint z theta) (numB (2 * m))‖ := by
          rw [norm_mul, norm_mul]
      _ = (evalR z (numB (2 * m)))⁻¹ *
            ‖SourceFourierTail.evalC (centeredPoint z theta) (numB (2 * m))‖ := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hmass_pos.le, hcf, mul_one]
  -- Bound ‖evalC t (numB (2*m))‖ ≤ (exp(-c0R*m) + exp(-v0R*m)) * evalR z (numB (2*m))
  have hnumB : numB (2 * m) = family d m 0 0 := by
    rw [family_source, paths_eq_numB (d + 1) m hmd]
  have htnorm : ‖centeredPoint z theta‖ = z := by
    unfold centeredPoint
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  set t : ℂ := centeredPoint z theta
  let h : ℕ := (m + 1) / 2
  let n : ℕ := m + 1
  let nb : ℕ := m - h + 1
  let ng : ℕ := n - nb
  let f := realTerm z d m 0 0
  let g := fun i => ‖complexTerm t d m 0 0 i‖
  have hn : n = nb + ng := by dsimp [n, nb, ng, h]; omega
  have hf_nn : ∀ i, 0 ≤ f i := fun i => (norm_nonneg _).trans (term_plain t z htnorm d m 0 0 i)
  -- Bad root terms: i < nb
  have hbad : (∑ i ∈ range nb, f i) ≤
      Real.exp (-v0R * (m : ℝ)) * evalR z (family d m 0 0) := by
    have hrb := root_bad_le z hz0.le d m 0 0 h (by omega) (by dsimp [h]; omega) (by omega)
    simp only [Nat.sub_zero] at hrb
    have htr_nn : 0 ≤ tiltRatio z 1 := tiltRatio_nonneg z hz0.le 1
    have htr_le : tiltRatio z 1 ≤ Real.exp (-2 * v0R) := by
      have htr_eq : tiltRatio z 1 = 1 - 2 * (z / (1 + z) ^ 2) := by
        unfold tiltRatio
        simp only [pow_one, Nat.mul_one]
        field_simp [show 1 + z ≠ 0 by positivity]
        ring
      rw [htr_eq]
      have h1 : 1 - 2 * (z / (1 + z) ^ 2) ≤ 1 - 2 * v0R := by linarith
      have h2 : 1 - 2 * v0R ≤ Real.exp (-2 * v0R) := by
        linarith [Real.add_one_le_exp (-2 * v0R)]
      linarith
    have hpow : (tiltRatio z 1) ^ h ≤ Real.exp (-v0R * (m : ℝ)) := by
      calc
        (tiltRatio z 1) ^ h ≤ (Real.exp (-2 * v0R)) ^ h := pow_le_pow_left₀ htr_nn htr_le h
        _ = Real.exp ((h : ℝ) * (-2 * v0R)) := (Real.exp_nat_mul _ h).symm
        _ ≤ Real.exp (-v0R * (m : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h2h : m ≤ 2 * h := by dsimp [h]; omega
            have h2hR : (m : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast h2h
            nlinarith only [h2hR, hv0_nn]
    exact hrb.trans (mul_le_mul_of_nonneg_right hpow (by rw [← hnumB]; exact hmass_pos.le))
  -- Good root terms: i ≥ nb
  have hunit_sq : (‖(1 : ℂ) + t‖ / (1 + z)) ^ 2 ≤ Real.exp (-4 * v0R * (23 / 48 : ℝ) ^ 2) := by
    have hsin := sin_half_ge_23_48 theta ht1 htpi
    have h1cos : 2 * (23 / 48 : ℝ) ^ 2 ≤ 1 - Real.cos theta := by
      have h1 : 1 - Real.cos theta = 2 * (Real.sin (theta / 2)) ^ 2 := by
        have hc := Real.cos_two_mul (theta / 2)
        rw [show 2 * (theta / 2) = theta by ring] at hc
        have hsc := Real.sin_sq_add_cos_sq (theta / 2)
        linarith only [hc, hsc]
      have hsq : (23 / 48 : ℝ) ^ 2 ≤ (Real.sin (theta / 2)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hsin 2
      linarith only [h1, hsq]
    rw [div_pow, norm_one_add_centeredPoint_sq]
    have hdiv_eq : ((1 + z) ^ 2 - 2 * z * (1 - Real.cos theta)) / (1 + z) ^ 2 =
        1 - 2 * (z / (1 + z) ^ 2) * (1 - Real.cos theta) := by
      field_simp [show 1 + z ≠ 0 by positivity]
    rw [hdiv_eq]
    have hprod : 4 * v0R * (23 / 48 : ℝ) ^ 2 ≤ 2 * (z / (1 + z) ^ 2) * (1 - Real.cos theta) := by
      have h1' : 2 * v0R ≤ 2 * (z / (1 + z) ^ 2) := by linarith only [hv0_le]
      have h2' := mul_le_mul h1' h1cos (by positivity) (by positivity)
      linarith only [h2']
    linarith only [hprod, Real.add_one_le_exp (-4 * v0R * (23 / 48 : ℝ) ^ 2)]
  have hunit : ‖(1 : ℂ) + t‖ ≤ Real.exp (-2 * v0R * (23 / 48 : ℝ) ^ 2) * (1 + z) := by
    have h1z : 0 < 1 + z := by positivity
    rw [← div_le_iff₀ h1z]
    have hsq_le : (‖(1 : ℂ) + t‖ / (1 + z)) ^ 2 ≤ (Real.exp (-2 * v0R * (23 / 48 : ℝ) ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      convert hunit_sq using 2
      ring
    have hnn1 : 0 ≤ ‖(1 : ℂ) + t‖ / (1 + z) := div_nonneg (norm_nonneg _) h1z.le
    have hnn2 : 0 ≤ Real.exp (-2 * v0R * (23 / 48 : ℝ) ^ 2) := (Real.exp_pos _).le
    nlinarith only [hsq_le, hnn1, hnn2, sq_nonneg (‖(1 : ℂ) + t‖ / (1 + z) - Real.exp (-2 * v0R * (23 / 48 : ℝ) ^ 2))]
  have hgood_term : ∀ i, g (nb + i) ≤ Real.exp (-c0R * (m : ℝ)) * f (nb + i) := by
    intro i
    have ht_bd := term_norm_bound t z htnorm d m 0 0 (nb + i)
      (Real.exp (-2 * v0R * (23 / 48 : ℝ) ^ 2)) (Real.exp_pos _).le hunit
    simp only [zero_add, Nat.sub_zero] at ht_bd
    have hexp_le : (Real.exp (-2 * v0R * (23 / 48 : ℝ) ^ 2)) ^ (2 * (nb + i)) ≤
        Real.exp (-c0R * (m : ℝ)) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hj : m ≤ 2 * (nb + i) := by dsimp [nb, h]; omega
      have hjR : (m : ℝ) ≤ (2 * (nb + i) : ℕ) := by exact_mod_cast hj
      have hv23 : 0 ≤ 2 * v0R * (23 / 48 : ℝ) ^ 2 := by positivity
      have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hjR, hc0_le, hv23, hmR]
    exact ht_bd.trans (mul_le_mul_of_nonneg_right hexp_le (hf_nn _))
  -- Combine bad + good
  have hnorm_sum : ‖SourceFourierTail.evalC t (family d m 0 0)‖ ≤
      (Real.exp (-c0R * (m : ℝ)) + Real.exp (-v0R * (m : ℝ))) * evalR z (family d m 0 0) := by
    rw [eval_family_C, eval_family_R]
    simp only [Nat.sub_zero]
    calc
      ‖∑ i ∈ range n, complexTerm t d m 0 0 i‖
        ≤ ∑ i ∈ range n, g i := norm_sum_le _ _
      _ = (∑ i ∈ range nb, g i) + ∑ i ∈ range ng, g (nb + i) := by rw [hn, sum_range_add]
      _ ≤ (∑ i ∈ range nb, f i) + ∑ i ∈ range ng, Real.exp (-c0R * (m : ℝ)) * f (nb + i) :=
          add_le_add (sum_le_sum (fun i _ => term_plain t z htnorm d m 0 0 i))
            (sum_le_sum (fun i _ => hgood_term i))
      _ = (∑ i ∈ range nb, f i) + Real.exp (-c0R * (m : ℝ)) * ∑ i ∈ range ng, f (nb + i) := by
          rw [← mul_sum]
      _ ≤ Real.exp (-v0R * (m : ℝ)) * (∑ i ∈ range n, f i) +
            Real.exp (-c0R * (m : ℝ)) * (∑ i ∈ range n, f i) := by
          apply add_le_add
          · simpa [eval_family_R] using hbad
          · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            rw [hn, sum_range_add]
            linarith [sum_nonneg (s := range nb) (fun i _ => hf_nn i)]
      _ = (Real.exp (-c0R * (m : ℝ)) + Real.exp (-v0R * (m : ℝ))) * ∑ i ∈ range n, f i := by
          ring
  rw [← hnumB] at hnorm_sum
  calc
    |ExactFourier.phase (numB (2 * m)) z k theta|
      ≤ ‖SourceFourierTail.evalC t (numB (2 * m))‖ / evalR z (numB (2 * m)) := hphase_le
    _ ≤ ((Real.exp (-c0R * (m : ℝ)) + Real.exp (-v0R * (m : ℝ))) *
          evalR z (numB (2 * m))) / evalR z (numB (2 * m)) :=
        div_le_div_of_nonneg_right hnorm_sum hmass_pos.le
    _ = Real.exp (-c0R * (m : ℝ)) + Real.exp (-v0R * (m : ℝ)) :=
        mul_div_cancel_right₀ _ hmass_pos.ne'

/-- High-arc `[1, π]` integral bound matching `volume c0 vu M + volume v0 vu M`. -/
theorem high_arc_integral_le (lo hi vu : ℚ) (M m d k : ℕ) (z V : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hmd : m < 2 ^ (d + 1))
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : (rows lo hi).all rowGood = true)
    (hvu : 0 < vu) (hV0 : 0 ≤ V) (hVu : V ≤ (vu : ℝ) * (m : ℝ))
    (hc0_ge : (2 : ℚ) ≤ (2 * (1 - 2 / (M : ℚ)) * ((rows lo hi).headD default).v * (23 / 48 : ℚ) ^ 2) * (M : ℚ))
    (hv0_ge : (2 : ℚ) ≤ ((rows lo hi).headD default).v * (M : ℚ)) :
    let v0 : ℚ := ((rows lo hi).headD default).v
    let c0 : ℚ := 2 * (1 - 2 / (M : ℚ)) * v0 * (23 / 48 : ℚ) ^ 2
    V ^ ((3 : ℝ) / 2) *
      ∫ theta in (1 : ℝ)..Real.pi,
        2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤
      (SingleGeometricLedger.volume c0 vu M : ℝ) + (SingleGeometricLedger.volume v0 vu M : ℝ) := by
  intro v0 c0
  have hz0 : 0 ≤ z := hlo.le.trans hlz
  have h1pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcont_lhs : Continuous (fun theta : ℝ =>
      2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta|) :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
      (continuous_abs.comp (jointPhase_continuous d m hmd z hz0 k))
  have hcont_c0 : Continuous (fun theta : ℝ => theta ^ 2 * Real.exp (-(c0 : ℝ) * (m : ℝ))) :=
    (continuous_pow 2).mul continuous_const
  have hcont_v0 : Continuous (fun theta : ℝ => theta ^ 2 * Real.exp (-(v0 : ℝ) * (m : ℝ))) :=
    (continuous_pow 2).mul continuous_const
  have hint_le : ∫ theta in (1 : ℝ)..Real.pi,
        2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤
      (∫ theta in (1 : ℝ)..Real.pi, theta ^ 2 * Real.exp (-(c0 : ℝ) * (m : ℝ))) +
      (∫ theta in (1 : ℝ)..Real.pi, theta ^ 2 * Real.exp (-(v0 : ℝ) * (m : ℝ))) := by
    rw [← intervalIntegral.integral_add
      (hcont_c0.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hcont_v0.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
    apply intervalIntegral.integral_mono_on h1pi
      (hcont_lhs.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      ((hcont_c0.add hcont_v0).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    intro theta htheta
    have hph := high_arc_phase_abs_le lo hi M m d k z theta hM hm hmd hlo hlz hzh hhi hgood
      htheta.1 htheta.2
    dsimp only at hph ⊢
    calc
      2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta|
        ≤ theta ^ 2 * (Real.exp (-(c0 : ℝ) * (m : ℝ)) + Real.exp (-(v0 : ℝ) * (m : ℝ))) :=
          mul_le_mul (two_mul_one_sub_cos_le_sq theta) hph (abs_nonneg _) (sq_nonneg _)
      _ = theta ^ 2 * Real.exp (-(c0 : ℝ) * (m : ℝ)) + theta ^ 2 * Real.exp (-(v0 : ℝ) * (m : ℝ)) := by
          ring
  have hvol_c0 := volume_integral_le c0 vu M m V (by omega) hm hvu hc0_ge hV0 hVu
  have hvol_v0 := volume_integral_le v0 vu M m V (by omega) hm hvu hv0_ge hV0 hVu
  have hmul := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hV0 ((3 : ℝ) / 2))
  rw [mul_add] at hmul
  linarith

/-- Combined exterior `[a, π]` tail bound: `slabTail + volume c0 vu M + volume v0 vu M`. -/
theorem exterior_tail_integral_le (lo hi vl vu a tails : ℚ) (M m d k : ℕ) (z V : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hd : 9 ≤ d + 1) (hmd : m < 2 ^ (d + 1))
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : (rows lo hi).all rowGood = true)
    (hvl : 0 < vl) (hvu : 0 < vu)
    (hVl : (vl : ℝ) * (m : ℝ) ≤ V) (hVu : V ≤ (vu : ℝ) * (m : ℝ))
    (ha0 : (0 : ℚ) ≤ a) (ha1 : a ≤ 1)
    (hslab : slabTail M vl vu (rows lo hi) 8 a = some tails)
    (hc0_ge : (2 : ℚ) ≤ (2 * (1 - 2 / (M : ℚ)) * ((rows lo hi).headD default).v * (23 / 48 : ℚ) ^ 2) * (M : ℚ))
    (hv0_ge : (2 : ℚ) ≤ ((rows lo hi).headD default).v * (M : ℚ)) :
    let v0 : ℚ := ((rows lo hi).headD default).v
    let c0 : ℚ := 2 * (1 - 2 / (M : ℚ)) * v0 * (23 / 48 : ℚ) ^ 2
    V ^ ((3 : ℝ) / 2) *
      ∫ theta in (a : ℝ)..Real.pi,
        2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤
      (tails : ℝ) + (SingleGeometricLedger.volume c0 vu M : ℝ) +
        (SingleGeometricLedger.volume v0 vu M : ℝ) := by
  intro v0 c0
  have hz0 : 0 ≤ z := hlo.le.trans hlz
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvlR : (0 : ℝ) < (vl : ℝ) := by exact_mod_cast hvl
  have hV0 : 0 ≤ V := (mul_nonneg hvlR.le hmR.le).trans hVl
  have hcont : Continuous (fun theta : ℝ =>
      2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta|) :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
      (continuous_abs.comp (jointPhase_continuous d m hmd z hz0 k))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a : ℝ) 1)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 1 Real.pi)
  rw [← hsplit, mul_add]
  have h1 := slabTail_integral_le lo hi vl vu M m d k 8 a tails z V
    hM hm hd hmd hlo hlz hzh hhi hgood hvl hvu hVl hVu ha0 hslab
  have ha1R : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  rw [min_eq_left ha1R] at h1
  have h2 := high_arc_integral_le lo hi vu M m d k z V
    hM hm hmd hlo hlz hzh hhi hgood hvu hV0 hVu hc0_ge hv0_ge
  change V ^ ((3 : ℝ) / 2) *
      ∫ theta in (1 : ℝ)..Real.pi,
        2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤
      (SingleGeometricLedger.volume c0 vu M : ℝ) + (SingleGeometricLedger.volume v0 vu M : ℝ) at h2
  linarith only [h1, h2]

end

end Swarm.BBFM7.ModerateExteriorTail

#print axioms Swarm.BBFM7.ModerateExteriorTail.slabTail_integral_le
#print axioms Swarm.BBFM7.ModerateExteriorTail.high_arc_phase_abs_le
#print axioms Swarm.BBFM7.ModerateExteriorTail.high_arc_integral_le
#print axioms Swarm.BBFM7.ModerateExteriorTail.exterior_tail_integral_le
