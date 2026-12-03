import Swarm.Contributions.BBFM7ModerateExteriorTail
import Swarm.Contributions.BBFM7ModerateSignedBridge
import Swarm.Contributions.BBFM7OuterEndpoints

/-!
Positivity of the signed Fourier curvature integral and detilted log-concavity
for any parameter `(m, z, k)` lying in an accepted cell of `SingleGeometricLedger`.
-/

open Polynomial Finset BinaryResearch MeasureTheory
open scoped BigOperators Interval

namespace Swarm.BBFM7.ModerateCurvatureIntegral

open Swarm.BBFM7.SingleGeometricLedger
open Swarm.BBFM7.ModerateRationalBounds
open Swarm.BBFM7.ModerateCellSoundness
open Swarm.BBFM7.ModerateExteriorTail
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss
open Swarm.BBFM7.SourcePathKernel.JointFourier
open Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
open Swarm.BBFM7.DenominatorDeletion
open Swarm.BBFM7.ModeratePolar
open Swarm.BBFM7.DeterministicModerateSource
open Swarm.BBFM7.ModerateSignedBridge
open Swarm.BBFM7.OuterEndpoints

noncomputable section

/-- Exact identity between `OuterEndpoints.mean` and `refMean (Nat.log 2 m + 1)`. -/
theorem outerMean_eq_refMean (m : ℕ) (z : ℝ) :
    OuterEndpoints.mean m z = refMean (Nat.log 2 m + 1) m z := by
  unfold OuterEndpoints.mean refMean
  apply Finset.sum_congr rfl
  intro i _
  unfold OuterEndpoints.term OuterEndpoints.p RetainedFourier.GoodPath.probability
  rw [levelRow_div, levelTilt_eq_pow]
  push_cast
  ring

/-- Exact identity between `OuterEndpoints.moderateShift` and `refMean - 4/(1-z)`. -/
theorem moderateShift_eq_refMean_sub (m : ℕ) (z : ℝ) :
    OuterEndpoints.moderateShift m z = refMean (Nat.log 2 m + 1) m z - 4 / (1 - z) := by
  unfold OuterEndpoints.moderateShift
  rw [outerMean_eq_refMean]

private lemma mul_ge_one_sub_add {A B x y : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 1 - x ≤ A) (hB : 1 - y ≤ B) :
    1 - (x + y) ≤ A * B := by
  by_cases hx1 : x ≤ 1
  · by_cases hy1 : y ≤ 1
    · nlinarith only [mul_le_mul hA hB (by linarith) hA0, mul_nonneg hx hy]
    · linarith only [mul_nonneg hA0 hB0, hx, hy1]
  · linarith only [mul_nonneg hA0 hB0, hx1, hy]

private lemma cos_ge_one_sub_half_sq (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := two_mul_one_sub_cos_le_sq x
  linarith

private lemma two_mul_one_sub_cos_ge (theta : ℝ) :
    theta ^ 2 * (1 - theta ^ 2 / 12) ≤ 2 * (1 - Real.cos theta) := by
  have h := RetainedFourier.cos_fourth_upper theta
  linarith

private lemma change_of_var_gauss_pow (V d a b : ℝ) (hV : 0 < V) (n : ℕ) :
    V ^ ((3 : ℝ) / 2) *
        ∫ theta in a..b, theta ^ (2 * n + 2) * Real.exp (-d * (V * theta ^ 2)) =
      (1 / V ^ n) *
        ∫ u in (Real.sqrt V * a)..(Real.sqrt V * b),
          u ^ (2 * n + 2) * Real.exp (-d * u ^ 2) := by
  have hsub := intervalIntegral.mul_integral_comp_mul_left
    (f := fun u : ℝ => u ^ (2 * n + 2) * Real.exp (-d * u ^ 2))
    (a := a) (b := b) (c := Real.sqrt V)
  have hV32 : V ^ ((3 : ℝ) / 2) = Real.sqrt V * V := by
    rw [Real.sqrt_eq_rpow]
    rw [show V ^ ((3 : ℝ) / 2) = V ^ ((1 : ℝ) / 2 + 1) by norm_num, Real.rpow_add hV, Real.rpow_one]
  calc
    V ^ ((3 : ℝ) / 2) *
        ∫ theta in a..b, theta ^ (2 * n + 2) * Real.exp (-d * (V * theta ^ 2))
      = ∫ theta in a..b,
          V ^ ((3 : ℝ) / 2) * (theta ^ (2 * n + 2) * Real.exp (-d * (V * theta ^ 2))) := by
          rw [← intervalIntegral.integral_const_mul]
    _ = ∫ theta in a..b,
          (1 / V ^ n) * (Real.sqrt V *
            ((Real.sqrt V * theta) ^ (2 * n + 2) * Real.exp (-d * (Real.sqrt V * theta) ^ 2))) := by
          apply intervalIntegral.integral_congr
          intro theta _
          dsimp only
          have hsq : (Real.sqrt V * theta) ^ 2 = V * theta ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hV.le]
          have hpow : (Real.sqrt V * theta) ^ (2 * n + 2) = V ^ (n + 1) * theta ^ (2 * n + 2) := by
            rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, hsq, mul_pow, ← pow_mul, mul_comm 2 (n + 1)]
          rw [hV32, hsq, hpow, pow_succ]
          have hVn : V ^ n ≠ 0 := pow_ne_zero n hV.ne'
          field_simp [hVn]
          ring
    _ = (1 / V ^ n) * (Real.sqrt V *
          ∫ theta in a..b,
            (Real.sqrt V * theta) ^ (2 * n + 2) * Real.exp (-d * (Real.sqrt V * theta) ^ 2)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = (1 / V ^ n) *
          ∫ u in (Real.sqrt V * a)..(Real.sqrt V * b), u ^ (2 * n + 2) * Real.exp (-d * u ^ 2) := by
          rw [hsub]

private lemma poleCost_mul_sq_le_one (z theta : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (ht0 : 0 ≤ theta) (htz : theta ≤ 1 - z) :
    DenominatorDeletion.poleCost z * theta ^ 2 ≤ 1 := by
  unfold DenominatorDeletion.poleCost
  have h1z : 0 < 1 - z := by linarith
  have h1pz : 0 < 1 + z := by linarith
  have hsq : theta ^ 2 ≤ (1 - z) ^ 2 := pow_le_pow_left₀ ht0 htz 2
  have hden : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [hden, mul_pow]
  have hpos : 0 ≤ 2 * z ^ 2 / ((1 - z) ^ 2 * (1 + z) ^ 2) := by positivity
  calc
    2 * z ^ 2 / ((1 - z) ^ 2 * (1 + z) ^ 2) * theta ^ 2
      ≤ 2 * z ^ 2 / ((1 - z) ^ 2 * (1 + z) ^ 2) * (1 - z) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hpos
    _ = 2 * z ^ 2 / (1 + z) ^ 2 := by
        field_simp [h1z.ne', h1pz.ne']
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith

/-- Unpacking `marginData M U c = some v` yields positivity of the signed
Fourier curvature integral for every `(m, z, k)` covered by cell `c`. -/
private lemma sl_pos_of_ge (x : ℚ) (hx : (1 : ℚ) / (grid : ℚ) ≤ x) : (0 : ℚ) < sl x := by
  unfold sl
  apply div_pos
  · exact_mod_cast Nat.sqrt_pos.mpr (by
      have hx0 : 0 < x := lt_of_lt_of_le (by unfold grid; norm_num) hx
      have hnum : (0 : ℤ) < x.num := Rat.num_pos.mpr hx0
      have hden : (0 : ℕ) < x.den := x.den_pos
      have hq : (x.den : ℚ) ≤ (x.num : ℚ) * (grid : ℚ) := by
        have := Rat.num_div_den x
        rw [← this] at hx
        have hd : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr hden
        have hg : (0 : ℚ) < (grid : ℚ) := by unfold grid; norm_num
        rw [div_le_div_iff₀ hg hd] at hx
        linarith
      have hnat : x.den ≤ x.num.toNat * grid * grid := by
        have h1 : (x.den : ℤ) ≤ x.num * (grid : ℤ) := by exact_mod_cast hq
        have hto : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg hnum.le
        rw [← hto] at h1
        have h2 : x.den ≤ x.num.toNat * grid := by exact_mod_cast h1
        have hg1 : 1 ≤ grid := by unfold grid; norm_num
        nlinarith
      exact Nat.div_pos hnat hden)
  · unfold grid; norm_num

set_option maxHeartbeats 1600000 in
theorem curvature_integral_nonneg_of_marginData (M m k : ℕ) (U : Option ℕ) (c : Cell) (v : ℚ) (z : ℝ)
    (hmargin : marginData M U c = some v) (hv : (0 : ℚ) ≤ v)
    (hm : M ≤ m)
    (hU : match U with | none => True | some n => m ≤ n)
    (hzl : ((1 / 3 + 5 * (c.l : ℚ) / (9 * 4096) : ℚ) : ℝ) ≤ z)
    (hzu : z ≤ ((1 / 3 + 5 * (c.u : ℚ) / (9 * 4096) : ℚ) : ℝ))
    (hk : (k : ℝ) = OuterEndpoints.moderateShift m z) :
    0 ≤ ∫ theta in (0 : ℝ)..Real.pi,
      2 * (1 - Real.cos theta) * jointPhase (Nat.log 2 m + 1) m z k theta := by
  -- Unpack all guards and bindings from marginData
  unfold marginData at hmargin
  dsimp only at hmargin
  set lo : ℚ := 1 / 3 + 5 * (c.l : ℚ) / (9 * 4096)
  set hi : ℚ := 1 / 3 + 5 * (c.u : ℚ) / (9 * 4096)
  set a : ℚ := (c.a : ℚ) / 256
  set S : ℚ := 4 / (1 - hi)
  by_cases hguard1 : 2048 ≤ M ∧ c.l < c.u ∧ c.u ≤ 4096 ∧ 0 < a ∧ a ≤ 1 - hi ∧ S * a ≤ 3 / 2
  swap
  · simp only [hguard1, not_false_eq_true, ↓reduceIte] at hmargin; simp at hmargin
  simp only [hguard1, and_self, not_true_eq_false, ↓reduceIte] at hmargin
  set rs : List Row := rows lo hi
  by_cases hgood : rs.all rowGood = true
  swap
  · simp only [hgood, Bool.not_false, ↓reduceIte] at hmargin; simp at hmargin
  simp only [hgood, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmargin
  set vl : ℚ := down (sumQ (rs.map (fun r => 2 * (r.w : ℚ) * r.v * (1 - (r.w : ℚ) / M))))
  set vu : ℚ := up (sumQ (rs.map (fun r => 2 * (r.w : ℚ) * r.V)) + pad)
  have hguard2 : (0 < vl ∧ vl ≤ vu) ∧ rs.all (fun r => decide (0 < den1 a r ∧ 0 < den2 a r)) = true := by
    by_contra hnot
    have hcond : (!(decide (0 < vl ∧ vl ≤ vu)) ||
        !(rs.all (fun r => decide (0 < den1 a r ∧ 0 < den2 a r)))) = true := by
      rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      by_cases h1 : 0 < vl ∧ vl ≤ vu
      · right
        exact Bool.eq_false_iff.mpr (fun ht => hnot ⟨h1, ht⟩)
      · left
        exact decide_eq_false h1
    simp only [hcond, ↓reduceIte] at hmargin
    cases hmargin
  have hguard2_false : (!(decide (0 < vl ∧ vl ≤ vu)) ||
      !(rs.all (fun r => decide (0 < den1 a r ∧ 0 < den2 a r)))) = false := by
    rw [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false']
    exact ⟨decide_eq_true hguard2.1, hguard2.2⟩
  simp only [hguard2_false, Bool.false_eq_true, ↓reduceIte] at hmargin
  set Qref : ℚ := pad + sumQ (rs.map (fun r => up ((r.w : ℚ) ^ 3 * r.V ^ 2 / den1 a r)))
  set E : ℚ := up (2 * hi ^ 2 / ((M : ℚ) * (1 - hi ^ 2) ^ 2))
  set J : ℚ := pad + sumQ (rs.map (fun r =>
    up ((r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
      (8 * r.U * (1 - 2 * r.q) / den2 a r))))
  set dr : ℚ := damp M a vu rs
  by_cases hdr : 0 < dr
  swap
  · simp only [hdr, not_false_eq_true, ↓reduceIte] at hmargin; simp at hmargin
  simp only [hdr, not_true_eq_false, ↓reduceIte] at hmargin
  cases hmb : momentBudget rs lo M U with
  | none =>
    rw [hmb] at hmargin; simp at hmargin
  | some qp =>
    rw [hmb] at hmargin
    dsimp only [Bind.bind, Option.bind] at hmargin
    set err : ℚ := up (qp.1 / (2 * vl) * gaussianI dr 4 +
      qp.2 * J / (6 * sl (M : ℚ) * vl ^ 2) * gaussianI dr 6 +
      J * J / (72 * (M : ℚ) * vl ^ 3) * gaussianI dr 8)
    set ref : ℚ := up ((S * S / (2 * vl * (M : ℚ)) + E / vl + 1 / (12 * vl * (M : ℚ))) * gaussianI (1 / 2) 4 +
      Qref / (vl * vl * (M : ℚ)) * gaussianI (1 / 2) 6 +
      gaussianTail (1 / 2) (a * sl (vl * (M : ℚ))))
    cases hslab : slabTail M vl vu rs 8 a with
    | none =>
      rw [hslab] at hmargin; simp at hmargin
    | some tails =>
      rw [hslab] at hmargin
      dsimp only [Bind.bind, Option.bind] at hmargin
      set v0 : ℚ := (rs.headD default).v
      set c0 : ℚ := 2 * (1 - 2 / (M : ℚ)) * v0 * (23 / 48 : ℚ) ^ 2
      by_cases hguard3 : 2 ≤ c0 * (M : ℚ) ∧ 2 ≤ v0 * (M : ℚ)
      swap
      · simp only [hguard3, ↓reduceIte] at hmargin; simp at hmargin
      simp only [hguard3, and_self, ↓reduceIte, Option.some.injEq] at hmargin
      -- Now v = down (5/4 - err - ref - (tails + volume c0 vu M + volume v0 vu M))
      have hv_le_raw : (v : ℝ) ≤ (5 / 4 : ℝ) - (err : ℝ) - (ref : ℝ) -
          ((tails : ℝ) + (SingleGeometricLedger.volume c0 vu M : ℝ) +
            (SingleGeometricLedger.volume v0 vu M : ℝ)) := by
        rw [← hmargin]
        have h := down_le_real (5 / 4 - err - ref -
          (tails + SingleGeometricLedger.volume c0 vu M + SingleGeometricLedger.volume v0 vu M))
        push_cast at h
        exact h
      -- Basic parameter facts
      let d : ℕ := Nat.log 2 m
      have hM : 2048 ≤ M := hguard1.1
      have hm2048 : 2048 ≤ m := hM.trans hm
      have hm0 : 0 < m := by omega
      have hmd : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have hd9 : 9 ≤ d + 1 := by
        have h11 : 11 ≤ d := by
          have : 2 ^ 11 ≤ m := by omega
          exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr this
        omega
      have hlo_ge : (1 / 3 : ℝ) ≤ (lo : ℝ) := by
        have hq : (1 / 3 : ℚ) ≤ lo := by
          dsimp [lo]; exact le_add_of_nonneg_right (by positivity)
        have hr : ((1 / 3 : ℚ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hq
        simpa using hr
      have hlo_pos : (0 : ℝ) < (lo : ℝ) := by linarith
      have hhi_le : (hi : ℝ) ≤ 8 / 9 := by
        have hu : (c.u : ℚ) ≤ 4096 := by exact_mod_cast hguard1.2.2.1
        have hq : hi ≤ 8 / 9 := by
          dsimp [hi]; linarith
        have hr : (hi : ℝ) ≤ ((8 / 9 : ℚ) : ℝ) := by exact_mod_cast hq
        simpa using hr
      have hhi1 : (hi : ℝ) ≤ 1 := by linarith
      have hz0 : 0 < z := lt_of_lt_of_le hlo_pos hzl
      have hz89 : z ≤ 8 / 9 := hzu.trans hhi_le
      have hz1 : z < 1 := by linarith
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hguard1.2.2.2.1
      have ha_le_1hi : (a : ℝ) ≤ 1 - (hi : ℝ) := by exact_mod_cast hguard1.2.2.2.2.1
      have ha1 : a ≤ 1 := by
        have hhi0 : (0 : ℚ) ≤ hi := by dsimp [hi]; positivity
        linarith [hguard1.2.2.2.2.1]
      have ha_le_pi : (a : ℝ) ≤ Real.pi := by
        have ha1R : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
        linarith [Real.pi_gt_three]
      have hSa_le : (S : ℝ) * (a : ℝ) ≤ 3 / 2 := by
        have hr : ((S * a : ℚ) : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := by exact_mod_cast hguard1.2.2.2.2.2
        simpa using hr
      have hvl_pos : (0 : ℝ) < (vl : ℝ) := by exact_mod_cast hguard2.1.1
      have hvu_pos : 0 < vu := lt_of_lt_of_le hguard2.1.1 hguard2.1.2
      have hvu_posR : (0 : ℝ) < (vu : ℝ) := by exact_mod_cast hvu_pos
      have hdr_posR : (0 : ℝ) < (dr : ℝ) := by exact_mod_cast hdr
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
      have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hMm : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      -- Variance enclosure
      set V : ℝ := refVariance (d + 1) m z
      have hV_bds := refVariance_bounds lo hi M m d z hM hm hd9 hlo_pos hzl hzu hhi_le hgood
      have hVl : (vl : ℝ) * (m : ℝ) ≤ V := by
        have h1 := hV_bds.1; rw [mul_comm] at h1; exact h1
      have hVu : V ≤ (vu : ℝ) * (m : ℝ) := by
        have h2 := hV_bds.2; rw [mul_comm] at h2; exact h2
      have hV_pos : 0 < V := lt_of_lt_of_le (mul_pos hvl_pos hmR) hVl
      have hV32_pos : 0 < V ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hV_pos _
      -- Continuity of integrand
      have hcont_phase : Continuous (fun theta : ℝ =>
          2 * (1 - Real.cos theta) * jointPhase (d + 1) m z k theta) :=
        (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
          (jointPhase_continuous d m hmd z hz0.le k)
      -- Split integral at `a`: [0, π] = [0, a] + [a, π]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_phase.intervalIntegrable (μ := MeasureTheory.volume) 0 (a : ℝ))
        (hcont_phase.intervalIntegrable (μ := MeasureTheory.volume) (a : ℝ) Real.pi)
      -- 1. Exterior tail [a, π] bound from Module 3
      have hext_abs := exterior_tail_integral_le lo hi vl vu a tails M m d k z V
        hM hm hd9 hmd hlo_pos hzl hzu hhi1 hgood hguard2.1.1 hvu_pos hVl hVu
        hguard1.2.2.2.1.le ha1 hslab hguard3.1 hguard3.2
      change V ^ ((3 : ℝ) / 2) *
          ∫ theta in (a : ℝ)..Real.pi,
            2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta| ≤
          (tails : ℝ) + (SingleGeometricLedger.volume c0 vu M : ℝ) +
            (SingleGeometricLedger.volume v0 vu M : ℝ) at hext_abs
      have hext_lower :
          -((tails : ℝ) + (SingleGeometricLedger.volume c0 vu M : ℝ) +
            (SingleGeometricLedger.volume v0 vu M : ℝ)) ≤
          V ^ ((3 : ℝ) / 2) *
            ∫ theta in (a : ℝ)..Real.pi,
              2 * (1 - Real.cos theta) * jointPhase (d + 1) m z k theta := by
        have hmono : -(∫ theta in (a : ℝ)..Real.pi,
              2 * (1 - Real.cos theta) * |jointPhase (d + 1) m z k theta|) ≤
            ∫ theta in (a : ℝ)..Real.pi,
              2 * (1 - Real.cos theta) * jointPhase (d + 1) m z k theta := by
          rw [← intervalIntegral.integral_neg]
          apply intervalIntegral.integral_mono_on ha_le_pi
            (((continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
              (continuous_abs.comp (jointPhase_continuous d m hmd z hz0.le k))).neg.intervalIntegrable
              (μ := MeasureTheory.volume) _ _)
            (hcont_phase.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          intro theta _
          dsimp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
          have h1 := two_mul_one_sub_cos_nonneg theta
          have h2 := neg_abs_le (jointPhase (d + 1) m z k theta)
          nlinarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_left hmono hV32_pos.le
        linarith only [hext_abs, hmul]
      -- 2. Main arc [0, a] bound using ModerateSignedBridge + Module 1 + Module 2
      set Sact : ℝ := 4 / (1 - z)
      have hSact_pos : 0 ≤ Sact := by dsimp [Sact]; positivity
      have hSlo_le : ((4 / (1 - lo) : ℚ) : ℝ) ≤ Sact := by
        dsimp [Sact]; push_cast
        have h1lo : 0 < 1 - (lo : ℝ) := by linarith [hzl.trans hzu, hhi_le]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      have hSact_le : Sact ≤ (S : ℝ) := by
        dsimp [Sact, S]; push_cast
        have h1hi : 0 < 1 - (hi : ℝ) := by linarith
        exact div_le_div_of_nonneg_left (by norm_num) h1hi (by linarith)
      have hk_ref : (k : ℝ) = refMean (d + 1) m z - Sact := by
        rw [hk, moderateShift_eq_refMean_sub]
      have hmain_arc :
          (5 / 4 : ℝ) - (ref : ℝ) - (err : ℝ) ≤
          V ^ ((3 : ℝ) / 2) *
            ∫ theta in (0 : ℝ)..(a : ℝ),
              2 * (1 - Real.cos theta) * jointPhase (d + 1) m z k theta := by
        -- Prove nonnegativity of Qref, E, J, qp.1, qp.2 cleanly
        have hE_nn : (0 : ℝ) ≤ (E : ℝ) := by
          have h1 : (0 : ℚ) ≤ 2 * hi ^ 2 / ((M : ℚ) * (1 - hi ^ 2) ^ 2) := by positivity
          have h2 := le_up_real (2 * hi ^ 2 / ((M : ℚ) * (1 - hi ^ 2) ^ 2))
          exact (by exact_mod_cast h1 : (0 : ℝ) ≤ _).trans h2
        have hQref_nn' : (0 : ℝ) ≤ (Qref : ℝ) := by
          have hpad : (0 : ℚ) ≤ pad := by unfold pad; norm_num
          have hsum : (0 : ℚ) ≤ sumQ (rs.map (fun r => up ((r.w : ℚ) ^ 3 * r.V ^ 2 / den1 a r))) := by
            have hle : ∀ x ∈ rs.map (fun r => up ((r.w : ℚ) ^ 3 * r.V ^ 2 / den1 a r)), (0 : ℚ) ≤ x := by
              intro x hx
              rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
              have hd1 : (0 : ℚ) < den1 a r := by
                have := List.all_eq_true.mp hguard2.2 r hr
                simp only [decide_eq_true_eq] at this
                exact this.1
              have hq : (0 : ℚ) ≤ (r.w : ℚ) ^ 3 * r.V ^ 2 / den1 a r := by positivity
              exact_mod_cast (by exact_mod_cast hq : (0 : ℝ) ≤ _).trans (le_up_real _)
            have hfold : ∀ (l : List ℚ) (acc : ℚ), 0 ≤ acc → (∀ x ∈ l, 0 ≤ x) →
                0 ≤ l.foldl (· + ·) acc := by
              intro l
              induction l with
              | nil => intro acc hacc _; exact hacc
              | cons y ys ihl =>
                intro acc hacc hall
                simp only [List.foldl_cons]
                exact ihl _ (add_nonneg hacc (hall y List.mem_cons_self))
                  (fun x hx => hall x (List.mem_cons_of_mem y hx))
            exact hfold _ 0 le_rfl hle
          exact_mod_cast add_nonneg hpad hsum
        have hraw := rawReserve_le_reserve lo hi a M hM hlo_pos (hzl.trans hzu) hhi1 hgood
        have hdr_le : (dr : ℝ) ≤ (rawReserve M a rs : ℝ) / (vu : ℝ) := by
          have h := down_le_real (rawReserve M a rs / vu)
          simpa [dr, damp] using h
        have hrate : (dr : ℝ) * V ≤
            (m : ℝ) * DeterministicModerateSource.reserve M (lo : ℝ) (a : ℝ) := by
          have h1' : (dr : ℝ) * V ≤ ((rawReserve M a rs : ℝ) / (vu : ℝ)) * ((vu : ℝ) * (m : ℝ)) :=
            mul_le_mul hdr_le hVu hV_pos.le (hdr_posR.le.trans hdr_le)
          have h2' : ((rawReserve M a rs : ℝ) / (vu : ℝ)) * ((vu : ℝ) * (m : ℝ)) =
              (m : ℝ) * (rawReserve M a rs : ℝ) := by
            field_simp [hvu_posR.ne']
          have h3' : (m : ℝ) * (rawReserve M a rs : ℝ) ≤
              (m : ℝ) * DeterministicModerateSource.reserve M (lo : ℝ) (a : ℝ) :=
            mul_le_mul_of_nonneg_left hraw hmR.le
          linarith only [h1', h2', h3']
        -- Pointwise lower bound on [0, a]
        let fMain : ℝ → ℝ := fun theta =>
          theta ^ 2 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2)) -
          ((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) *
            (theta ^ 4 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))) -
          (m : ℝ) * (Qref : ℝ) *
            (theta ^ 6 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2)))
        let fErr : ℝ → ℝ := fun theta =>
          ((m : ℝ) * (qp.1 : ℝ) / 2) * (theta ^ 4 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) +
          (Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) *
            (theta ^ 6 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) +
          (((m : ℝ) * (J : ℝ)) ^ 2 / 72) *
            (theta ^ 8 * Real.exp (-(dr : ℝ) * (V * theta ^ 2)))
        have hpt : ∀ theta ∈ Set.Icc (0 : ℝ) (a : ℝ),
            fMain theta - fErr theta ≤
              2 * (1 - Real.cos theta) * jointPhase (d + 1) m z k theta := by
          intro theta htheta
          have ht0 : 0 ≤ theta := htheta.1
          have hta : theta ≤ (a : ℝ) := htheta.2
          have hcut : Sact * theta ≤ Real.pi / 2 := by
            have h1 : Sact * theta ≤ (S : ℝ) * (a : ℝ) :=
              mul_le_mul hSact_le hta ht0 (hSact_pos.trans hSact_le)
            linarith [Real.pi_gt_three, hSa_le]
          have hsigned := actual_source_signed_deterministic m M d k (lo : ℝ) z Sact theta (a : ℝ)
            hM hm hd9 hmd hlo_pos.le hzl hz0 hz89 hSact_pos ht0 hta hcut hk_ref
          rw [← jointPhase_eq (d + 1) m hmd z hz0.le k theta] at hsigned
          have h1cos_nn := two_mul_one_sub_cos_nonneg theta
          -- Lower bound the main product
          have href_lb :
              fMain theta ≤
                2 * (1 - Real.cos theta) *
                  (DenominatorDeletion.refNorm (d + 1) m z (centeredPoint z theta) *
                    (1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta)) := by
            have hnorm_eq := refNorm_eq_referenceAmp (d + 1) m z theta hz0.le hz89
            have hamp := referenceAmp_lower (d + 1) m z theta hz0.le hz89 ht0
            rw [← hnorm_eq] at hamp
            have hQ := referenceCost_le_Qref lo hi a m d z theta hd9 hlo_pos hzl hzu hhi_le
              ht0 hta hgood hguard2.2
            have hE := poleCost_le_M_mul_E hi M z (by omega) hz0.le hzu (by linarith)
            have hpole_nn : 0 ≤ 1 - DenominatorDeletion.poleCost z * theta ^ 2 := by
              have htz : theta ≤ 1 - z := hta.trans (ha_le_1hi.trans (by linarith))
              linarith [poleCost_mul_sq_le_one z theta hz0.le hz1 ht0 htz]
            have hcos_nn : 0 ≤ Real.cos (Sact * theta) :=
              Real.cos_nonneg_of_neg_pi_div_two_le_of_le
                (by have := mul_nonneg hSact_pos ht0; linarith [Real.pi_pos]) hcut
            have hcos_lb : 1 - (S : ℝ) ^ 2 * theta ^ 2 / 2 ≤ Real.cos (Sact * theta) := by
              have h1 := cos_ge_one_sub_half_sq (Sact * theta)
              have h2 : (Sact * theta) ^ 2 ≤ ((S : ℝ) * theta) ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg hSact_pos ht0) (mul_le_mul_of_nonneg_right hSact_le ht0) 2
              nlinarith only [h1, h2]
            have hpole_lb : 1 - (M : ℝ) * (E : ℝ) * theta ^ 2 ≤
                1 - DenominatorDeletion.poleCost z * theta ^ 2 := by
              have := mul_le_mul_of_nonneg_right hE (sq_nonneg theta)
              linarith only [this]
            have hexp_rc : 1 - (m : ℝ) * (Qref : ℝ) * theta ^ 4 ≤
                Real.exp (-referenceCost (d + 1) m z theta) := by
              have h1 := Real.add_one_le_exp (-referenceCost (d + 1) m z theta)
              linarith only [h1, hQ]
            have hprod1 : 1 - ((M : ℝ) * (E : ℝ) * theta ^ 2 + (S : ℝ) ^ 2 * theta ^ 2 / 2) ≤
                (1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta) :=
              mul_ge_one_sub_add hpole_nn hcos_nn
                (by positivity) (by positivity) hpole_lb hcos_lb
            have hprod2 : 1 - ((m : ℝ) * (Qref : ℝ) * theta ^ 4 +
                ((M : ℝ) * (E : ℝ) * theta ^ 2 + (S : ℝ) ^ 2 * theta ^ 2 / 2)) ≤
                Real.exp (-referenceCost (d + 1) m z theta) *
                  ((1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta)) :=
              mul_ge_one_sub_add (Real.exp_pos _).le (mul_nonneg hpole_nn hcos_nn)
                (by positivity) (by positivity) hexp_rc hprod1
            have h2cos_lb := two_mul_one_sub_cos_ge theta
            have h1_12_nn : 0 ≤ 1 - theta ^ 2 / 12 := by
              have ha1R : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
              have : theta ^ 2 ≤ 1 := by nlinarith only [ht0, hta, ha1R]
              linarith only [this]
            have hfactor_ge :
                theta ^ 2 * (1 - theta ^ 2 / 12) *
                  (Real.exp (-(V * theta ^ 2 / 2)) *
                    (Real.exp (-referenceCost (d + 1) m z theta) *
                      ((1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta)))) ≤
                2 * (1 - Real.cos theta) *
                  (DenominatorDeletion.refNorm (d + 1) m z (centeredPoint z theta) *
                    (1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta)) := by
              have hamp' : Real.exp (-(V * theta ^ 2 / 2)) * Real.exp (-referenceCost (d + 1) m z theta) ≤
                  DenominatorDeletion.refNorm (d + 1) m z (centeredPoint z theta) := by
                rw [← Real.exp_add]
                convert hamp using 2
                ring
              have hinner : Real.exp (-(V * theta ^ 2 / 2)) *
                    (Real.exp (-referenceCost (d + 1) m z theta) *
                      ((1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta))) ≤
                  DenominatorDeletion.refNorm (d + 1) m z (centeredPoint z theta) *
                    (1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta) := by
                rw [← mul_assoc, mul_assoc (DenominatorDeletion.refNorm _ _ _ _)]
                exact mul_le_mul_of_nonneg_right hamp' (mul_nonneg hpole_nn hcos_nn)
              exact mul_le_mul h2cos_lb hinner
                (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (mul_nonneg hpole_nn hcos_nn)))
                h1cos_nn
            have hprod3 :
                1 - (theta ^ 2 / 12 + ((m : ℝ) * (Qref : ℝ) * theta ^ 4 +
                  ((M : ℝ) * (E : ℝ) * theta ^ 2 + (S : ℝ) ^ 2 * theta ^ 2 / 2))) ≤
                (1 - theta ^ 2 / 12) *
                  (Real.exp (-referenceCost (d + 1) m z theta) *
                    ((1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta))) :=
              mul_ge_one_sub_add h1_12_nn
                (mul_nonneg (Real.exp_pos _).le (mul_nonneg hpole_nn hcos_nn))
                (by positivity) (by positivity) le_rfl hprod2
            have hmul3 := mul_le_mul_of_nonneg_left hprod3
              (mul_nonneg (sq_nonneg theta) (Real.exp_pos (-(1 / 2 : ℝ) * (V * theta ^ 2))).le)
            have hexp_eq : Real.exp (-(V * theta ^ 2 / 2)) = Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2)) := by
              congr 1; ring
            rw [hexp_eq] at hfactor_ge
            have hrew1 : theta ^ 2 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2)) *
                (1 - (theta ^ 2 / 12 + ((m : ℝ) * (Qref : ℝ) * theta ^ 4 +
                  ((M : ℝ) * (E : ℝ) * theta ^ 2 + (S : ℝ) ^ 2 * theta ^ 2 / 2)))) =
                fMain theta := by
              dsimp [fMain]; ring
            have hrew2 : theta ^ 2 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2)) *
                ((1 - theta ^ 2 / 12) *
                  (Real.exp (-referenceCost (d + 1) m z theta) *
                    ((1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta)))) =
                theta ^ 2 * (1 - theta ^ 2 / 12) *
                  (Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2)) *
                    (Real.exp (-referenceCost (d + 1) m z theta) *
                      ((1 - DenominatorDeletion.poleCost z * theta ^ 2) * Real.cos (Sact * theta)))) := by
              ring
            linarith only [hmul3, hfactor_ge, hrew1, hrew2]
          -- Upper bound the pathPayment error term
          have herr_ub :
              2 * (1 - Real.cos theta) *
                (Real.exp (-(m : ℝ) * DeterministicModerateSource.reserve M (lo : ℝ) (a : ℝ) * theta ^ 2) *
                  jointExpect (d + 1) m m 0 z (pathPayment (d + 1) m z Sact theta)) ≤
              fErr theta := by
            have hpay_exp := pathPayment_expect_le lo hi a M m d U z Sact theta qp
              (by omega) hm hd9 (by cases U with | none => trivial | some n => exact hU)
              hlo_pos hzl hzu hhi_le hSlo_le ht0 hta hgood hguard2.2 hmb
            change jointExpect (d + 1) m m 0 z (pathPayment (d + 1) m z Sact theta) ≤
              (m : ℝ) * (qp.1 : ℝ) / 2 * theta ^ 2 +
              Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6) * theta ^ 4 +
              ((m : ℝ) * (J : ℝ)) ^ 2 / 72 * theta ^ 6 at hpay_exp
            have hpay_nn : 0 ≤ jointExpect (d + 1) m m 0 z (pathPayment (d + 1) m z Sact theta) := by
              have h := joint_mono (d + 1) m m 0 le_rfl z hz0.le (fun _ => 0)
                (pathPayment (d + 1) m z Sact theta)
                (fun l => pathPayment_nonneg (d + 1) m z Sact theta l hz0.le hz89 ht0)
              rw [joint_const (d + 1) m m 0 le_rfl z hz0.le] at h
              exact h
            have hexp_le :
                Real.exp (-(m : ℝ) * DeterministicModerateSource.reserve M (lo : ℝ) (a : ℝ) * theta ^ 2) ≤
                Real.exp (-(dr : ℝ) * (V * theta ^ 2)) := by
              apply Real.exp_le_exp.mpr
              have := mul_le_mul_of_nonneg_right hrate (sq_nonneg theta)
              linarith only [this]
            have hprod := mul_le_mul (two_mul_one_sub_cos_le_sq theta)
              (mul_le_mul hexp_le hpay_exp hpay_nn (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le hpay_nn) (sq_nonneg theta)
            have hrew : theta ^ 2 * (Real.exp (-(dr : ℝ) * (V * theta ^ 2)) *
                ((m : ℝ) * (qp.1 : ℝ) / 2 * theta ^ 2 +
                  Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6) * theta ^ 4 +
                  ((m : ℝ) * (J : ℝ)) ^ 2 / 72 * theta ^ 6)) = fErr theta := by
              dsimp [fErr]; ring
            linarith only [hprod, hrew]
          have hmul_s := mul_le_mul_of_nonneg_left hsigned h1cos_nn
          linarith only [hmul_s, href_lb, herr_ub]
        -- Integrate hpt on [0, a]
        have hcont_g : ∀ (r : ℝ) (n : ℕ), Continuous (fun theta : ℝ =>
            theta ^ n * Real.exp (-r * (V * theta ^ 2))) := fun r n =>
          (continuous_pow n).mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.mul (continuous_pow 2))))
        have hcont_main : Continuous fMain :=
          ((hcont_g (1 / 2) 2).sub (continuous_const.mul (hcont_g (1 / 2) 4))).sub
            (continuous_const.mul (hcont_g (1 / 2) 6))
        have hcont_err : Continuous fErr :=
          ((continuous_const.mul (hcont_g (dr : ℝ) 4)).add
            (continuous_const.mul (hcont_g (dr : ℝ) 6))).add
            (continuous_const.mul (hcont_g (dr : ℝ) 8))
        have hint_pt : (∫ theta in (0 : ℝ)..(a : ℝ), fMain theta) -
            (∫ theta in (0 : ℝ)..(a : ℝ), fErr theta) ≤
            ∫ theta in (0 : ℝ)..(a : ℝ),
              2 * (1 - Real.cos theta) * jointPhase (d + 1) m z k theta := by
          rw [← intervalIntegral.integral_sub
            (hcont_main.intervalIntegrable (μ := MeasureTheory.volume) _ _)
            (hcont_err.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
          exact intervalIntegral.integral_mono_on ha_pos.le
            ((hcont_main.sub hcont_err).intervalIntegrable (μ := MeasureTheory.volume) _ _)
            (hcont_phase.intervalIntegrable (μ := MeasureTheory.volume) _ _)
            hpt
        -- Evaluate V^(3/2) * ∫ fMain ≥ 5/4 - ref
        have hmain_val : (5 / 4 : ℝ) - (ref : ℝ) ≤
            V ^ ((3 : ℝ) / 2) * ∫ theta in (0 : ℝ)..(a : ℝ), fMain theta := by
          have hsplit1 : ∫ theta in (0 : ℝ)..(a : ℝ), fMain theta =
              (∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 2 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))) -
              ((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) *
                (∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 4 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))) -
              (m : ℝ) * (Qref : ℝ) *
                (∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 6 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))) := by
            dsimp only [fMain]
            have hi2 : IntervalIntegrable
                (fun theta : ℝ => theta ^ 2 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2)))
                MeasureTheory.volume 0 (a : ℝ) :=
              (hcont_g (1 / 2) 2).intervalIntegrable _ _
            have hi4 : IntervalIntegrable
                (fun theta : ℝ => ((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) *
                  (theta ^ 4 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))))
                MeasureTheory.volume 0 (a : ℝ) :=
              ((hcont_g (1 / 2) 4).const_mul _).intervalIntegrable _ _
            have hi6 : IntervalIntegrable
                (fun theta : ℝ => (m : ℝ) * (Qref : ℝ) *
                  (theta ^ 6 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))))
                MeasureTheory.volume 0 (a : ℝ) :=
              ((hcont_g (1 / 2) 6).const_mul _).intervalIntegrable _ _
            rw [intervalIntegral.integral_sub (hi2.sub hi4) hi6,
              intervalIntegral.integral_sub hi2 hi4,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          rw [hsplit1, mul_sub, mul_sub]
          -- Term 0: main Gaussian lower bound
          have hT0 : (5 / 4 : ℝ) - (gaussianTail (1 / 2) (a * sl (vl * (M : ℚ))) : ℝ) ≤
              V ^ ((3 : ℝ) / 2) *
                ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 2 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2)) := by
            have hcv := change_of_var_gauss_pow V (1 / 2) 0 (a : ℝ) hV_pos 0
            simp only [mul_zero, pow_zero, div_one, one_mul, zero_add] at hcv
            rw [hcv]
            have hvl_ge : (1 : ℚ) / (grid : ℚ) ≤ vl := by
              have hg : (0 : ℚ) < (grid : ℚ) := by unfold grid; norm_num
              have hfl : (0 : ℤ) < ⌊sumQ (rs.map (fun r => 2 * (r.w : ℚ) * r.v * (1 - (r.w : ℚ) / M))) * (grid : ℚ)⌋ := by
                have hpos : (0 : ℚ) < (⌊sumQ (rs.map (fun r => 2 * (r.w : ℚ) * r.v * (1 - (r.w : ℚ) / M))) * (grid : ℚ)⌋ : ℚ) / (grid : ℚ) := hguard2.1.1
                exact_mod_cast (div_pos_iff_of_pos_right hg).mp hpos
              have h1 : (1 : ℚ) ≤ (⌊sumQ (rs.map (fun r => 2 * (r.w : ℚ) * r.v * (1 - (r.w : ℚ) / M))) * (grid : ℚ)⌋ : ℚ) := by
                exact_mod_cast hfl
              exact div_le_div_of_nonneg_right h1 hg.le
            have hvlM_ge : (1 : ℚ) / (grid : ℚ) ≤ vl * (M : ℚ) := by
              have hM1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (by omega : 1 ≤ M)
              nlinarith [hvl_ge, hM1, (by unfold grid; norm_num : (0 : ℚ) < 1 / (grid : ℚ))]
            have hvlM_pos : (0 : ℚ) < vl * (M : ℚ) :=
              lt_of_lt_of_le (by unfold grid; norm_num) hvlM_ge
            have hb_pos : (0 : ℚ) < a * sl (vl * (M : ℚ)) :=
              mul_pos hguard1.2.2.2.1 (sl_pos_of_ge _ hvlM_ge)
            have hb_le : ((a * sl (vl * (M : ℚ)) : ℚ) : ℝ) ≤ Real.sqrt V * (a : ℝ) := by
              have hsl := sl_le_sqrt (vl * (M : ℚ)) hvlM_pos.le
              have hVM : (vl : ℝ) * (M : ℝ) ≤ V := (mul_le_mul_of_nonneg_left hMm hvl_pos.le).trans hVl
              have hrt : (sl (vl * (M : ℚ)) : ℝ) ≤ Real.sqrt V := by
                push_cast at hsl
                exact hsl.trans (Real.sqrt_le_sqrt hVM)
              push_cast
              rw [mul_comm (Real.sqrt V) (a : ℝ)]
              exact mul_le_mul_of_nonneg_left hrt ha_pos.le
            exact main_gaussian_lower (a * sl (vl * (M : ℚ))) hb_pos (Real.sqrt V * (a : ℝ)) hb_le
          -- Term 1: quartic reference error
          have hT1 : V ^ ((3 : ℝ) / 2) * (((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) *
                ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 4 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))) ≤
              (((S * S / (2 * vl * (M : ℚ)) + E / vl + 1 / (12 * vl * (M : ℚ))) *
                gaussianI (1 / 2) 4 : ℚ) : ℝ) := by
            have hcv := change_of_var_gauss_pow V (1 / 2) 0 (a : ℝ) hV_pos 1
            simp only [mul_zero, pow_one] at hcv
            have hrew : V ^ ((3 : ℝ) / 2) * (((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) *
                  ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 4 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))) =
                (((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) / V) *
                  ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 4 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
              rw [mul_left_comm, hcv]; ring
            rw [hrew]
            have hI4 := intervalIntegral_gauss_le_gaussianI (1 / 2) (by norm_num) (Real.sqrt V * (a : ℝ))
              (by positivity) 2
            simp only [show 2 * 2 = 4 by norm_num] at hI4
            push_cast at hI4
            have hcoeff : ((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) / V ≤
                ((S * S / (2 * vl * (M : ℚ)) + E / vl + 1 / (12 * vl * (M : ℚ)) : ℚ) : ℝ) := by
              have hVM : (vl : ℝ) * (M : ℝ) ≤ V := (mul_le_mul_of_nonneg_left hMm hvl_pos.le).trans hVl
              have hdiv : ((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) / V ≤
                  ((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) / ((vl : ℝ) * (M : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (mul_pos hvl_pos hMR) hVM
              push_cast
              calc
                ((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) / V
                  ≤ ((S : ℝ) ^ 2 / 2 + (M : ℝ) * (E : ℝ) + 1 / 12) / ((vl : ℝ) * (M : ℝ)) := hdiv
                _ = (S : ℝ) * (S : ℝ) / (2 * (vl : ℝ) * (M : ℝ)) + (E : ℝ) / (vl : ℝ) +
                      1 / (12 * (vl : ℝ) * (M : ℝ)) := by
                    field_simp [hvl_pos.ne', hMR.ne']
            have hI4_nn : 0 ≤ ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 4 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
              intervalIntegral.integral_nonneg (by positivity) (fun u _ => by positivity)
            push_cast at hcoeff ⊢
            have hcoeff_nn : 0 ≤ (S : ℝ) * (S : ℝ) / (2 * (vl : ℝ) * (M : ℝ)) +
                (E : ℝ) / (vl : ℝ) + 1 / (12 * (vl : ℝ) * (M : ℝ)) := by
              have hS2 : 0 ≤ (S : ℝ) * (S : ℝ) := mul_self_nonneg _
              positivity
            exact mul_le_mul hcoeff hI4 hI4_nn hcoeff_nn
          -- Term 2: sextic reference error
          have hT2 : V ^ ((3 : ℝ) / 2) * ((m : ℝ) * (Qref : ℝ) *
                ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 6 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))) ≤
              ((Qref / (vl * vl * (M : ℚ)) * gaussianI (1 / 2) 6 : ℚ) : ℝ) := by
            have hcv := change_of_var_gauss_pow V (1 / 2) 0 (a : ℝ) hV_pos 2
            simp only [mul_zero] at hcv
            have hrew : V ^ ((3 : ℝ) / 2) * ((m : ℝ) * (Qref : ℝ) *
                  ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 6 * Real.exp (-(1 / 2 : ℝ) * (V * theta ^ 2))) =
                ((m : ℝ) * (Qref : ℝ) / V ^ 2) *
                  ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 6 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
              rw [mul_left_comm, hcv]; ring
            rw [hrew]
            have hI6 := intervalIntegral_gauss_le_gaussianI (1 / 2) (by norm_num) (Real.sqrt V * (a : ℝ))
              (by positivity) 3
            simp only [show 2 * 3 = 6 by norm_num] at hI6
            push_cast at hI6
            have hcoeff : (m : ℝ) * (Qref : ℝ) / V ^ 2 ≤ ((Qref / (vl * vl * (M : ℚ)) : ℚ) : ℝ) := by
              have hV2 : ((vl : ℝ) * (m : ℝ)) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hVl 2
              push_cast
              calc
                (m : ℝ) * (Qref : ℝ) / V ^ 2
                  ≤ (m : ℝ) * (Qref : ℝ) / ((vl : ℝ) * (m : ℝ)) ^ 2 :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hV2
                _ = (Qref : ℝ) / ((vl : ℝ) * (vl : ℝ) * (m : ℝ)) := by
                    field_simp [hvl_pos.ne', hmR.ne']
                _ ≤ (Qref : ℝ) / ((vl : ℝ) * (vl : ℝ) * (M : ℝ)) :=
                    div_le_div_of_nonneg_left hQref_nn' (by positivity)
                      (mul_le_mul_of_nonneg_left hMm (by positivity))
            have hI6_nn : 0 ≤ ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 6 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
              intervalIntegral.integral_nonneg (by positivity) (fun u _ => by positivity)
            push_cast at hcoeff ⊢
            exact mul_le_mul hcoeff hI6 hI6_nn (by positivity)
          have href_up := le_up_real ((S * S / (2 * vl * (M : ℚ)) + E / vl + 1 / (12 * vl * (M : ℚ))) *
            gaussianI (1 / 2) 4 + Qref / (vl * vl * (M : ℚ)) * gaussianI (1 / 2) 6 +
            gaussianTail (1 / 2) (a * sl (vl * (M : ℚ))))
          push_cast at href_up hT1 hT2
          change _ ≤ (ref : ℝ) at href_up
          linarith only [hT0, hT1, hT2, href_up]
        -- Evaluate V^(3/2) * ∫ fErr ≤ err
        have herr_val : V ^ ((3 : ℝ) / 2) * ∫ theta in (0 : ℝ)..(a : ℝ), fErr theta ≤ (err : ℝ) := by
          have hsplit2 : ∫ theta in (0 : ℝ)..(a : ℝ), fErr theta =
              ((m : ℝ) * (qp.1 : ℝ) / 2) *
                (∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 4 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) +
              (Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) *
                (∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 6 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) +
              (((m : ℝ) * (J : ℝ)) ^ 2 / 72) *
                (∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 8 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) := by
            dsimp only [fErr]
            have hi4 : IntervalIntegrable
                (fun theta : ℝ => ((m : ℝ) * (qp.1 : ℝ) / 2) *
                  (theta ^ 4 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))))
                MeasureTheory.volume 0 (a : ℝ) :=
              ((hcont_g (dr : ℝ) 4).const_mul _).intervalIntegrable _ _
            have hi6 : IntervalIntegrable
                (fun theta : ℝ => (Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) *
                  (theta ^ 6 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))))
                MeasureTheory.volume 0 (a : ℝ) :=
              ((hcont_g (dr : ℝ) 6).const_mul _).intervalIntegrable _ _
            have hi8 : IntervalIntegrable
                (fun theta : ℝ => (((m : ℝ) * (J : ℝ)) ^ 2 / 72) *
                  (theta ^ 8 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))))
                MeasureTheory.volume 0 (a : ℝ) :=
              ((hcont_g (dr : ℝ) 8).const_mul _).intervalIntegrable _ _
            rw [intervalIntegral.integral_add (hi4.add hi6) hi8,
              intervalIntegral.integral_add hi4 hi6,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
          rw [hsplit2, mul_add, mul_add]
          -- Nonnegativity of qp.1, qp.2, J
          have hmb_snd := momentBudget_sound lo hi M m d U z Sact qp (by omega) hm hd9 (by cases U with | none => trivial | some n => exact hU)
            hlo_pos hzl hzu hhi_le hSlo_le hgood hmb
          have hq_nn : (0 : ℝ) ≤ (qp.1 : ℝ) := by
            have h0 : 0 ≤ jointExpect (d + 1) m m 0 z
                (fun l => max 0 (meanLoss (d + 1) z l * (meanLoss (d + 1) z l - 2 * Sact))) := by
              have h := joint_mono (d + 1) m m 0 le_rfl z hz0.le (fun _ => 0)
                (fun l => max 0 (meanLoss (d + 1) z l * (meanLoss (d + 1) z l - 2 * Sact)))
                (fun _ => le_max_left _ _)
              rw [joint_const (d + 1) m m 0 le_rfl z hz0.le] at h
              exact h
            have h1 := hmb_snd.1
            dsimp only [ModeratePolar.adverse] at h1
            nlinarith only [h0, h1, hmR]
          have hp_nn : (0 : ℝ) ≤ (qp.2 : ℝ) := by
            have h0 : 0 ≤ jointExpect (d + 1) m m 0 z (fun l => max 0 (meanLoss (d + 1) z l - Sact)) := by
              have h := joint_mono (d + 1) m m 0 le_rfl z hz0.le (fun _ => 0)
                (fun l => max 0 (meanLoss (d + 1) z l - Sact))
                (fun _ => le_max_left _ _)
              rw [joint_const (d + 1) m m 0 le_rfl z hz0.le] at h
              exact h
            have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
            nlinarith only [h0, hmb_snd.2, hsm]
          have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := by
            -- Direct proof from J = pad + sumQ (...)
            have hpad : (0 : ℚ) ≤ pad := by unfold pad; norm_num
            have hsum : (0 : ℚ) ≤ sumQ (rs.map (fun r =>
                up ((r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
                  (8 * r.U * (1 - 2 * r.q) / den2 a r)))) := by
              have hle : ∀ x ∈ rs.map (fun r =>
                  up ((r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
                    (8 * r.U * (1 - 2 * r.q) / den2 a r))), (0 : ℚ) ≤ x := by
                intro x hx
                rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
                have hg := List.all_eq_true.mp hgood r hr
                simp only [rowGood, decide_eq_true_eq] at hg
                have hd12 := List.all_eq_true.mp hguard2.2 r hr
                simp only [decide_eq_true_eq] at hd12
                have hp12 : (0 : ℚ) ≤ 1 - 2 * r.p := by linarith [hg.2.1, hg.2.2.1]
                have h1 : (0 : ℚ) ≤ 2 * r.V * (1 - 2 * r.p) / den1 a r := by
                  have hVnn : (0 : ℚ) ≤ r.V := hg.2.2.2.2.2.2.2.2.2.1
                  have hd1 := hd12.1
                  positivity
                have hq : (0 : ℚ) ≤ (r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
                    (8 * r.U * (1 - 2 * r.q) / den2 a r) :=
                  mul_nonneg (sq_nonneg _) (h1.trans (le_max_left _ _))
                exact_mod_cast (by exact_mod_cast hq : (0 : ℝ) ≤ _).trans (le_up_real _)
              have hfold : ∀ (l : List ℚ) (acc : ℚ), 0 ≤ acc → (∀ x ∈ l, 0 ≤ x) →
                  0 ≤ l.foldl (· + ·) acc := by
                intro l; induction l with
                | nil => intro acc hacc _; exact hacc
                | cons y ys ihl =>
                  intro acc hacc hall
                  simp only [List.foldl_cons]
                  exact ihl _ (add_nonneg hacc (hall y List.mem_cons_self))
                    (fun x hx => hall x (List.mem_cons_of_mem y hx))
              exact hfold _ 0 le_rfl hle
            exact_mod_cast add_nonneg hpad hsum
          -- E1: θ^4 term
          have hE1 : V ^ ((3 : ℝ) / 2) * (((m : ℝ) * (qp.1 : ℝ) / 2) *
                ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 4 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) ≤
              ((qp.1 / (2 * vl) * gaussianI dr 4 : ℚ) : ℝ) := by
            have hcv := change_of_var_gauss_pow V (dr : ℝ) 0 (a : ℝ) hV_pos 1
            simp only [mul_zero, pow_one] at hcv
            have hrew : V ^ ((3 : ℝ) / 2) * (((m : ℝ) * (qp.1 : ℝ) / 2) *
                  ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 4 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) =
                (((m : ℝ) * (qp.1 : ℝ) / 2) / V) *
                  ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 4 * Real.exp (-(dr : ℝ) * u ^ 2) := by
              rw [mul_left_comm, hcv]; ring
            rw [hrew]
            have hI4 := intervalIntegral_gauss_le_gaussianI dr hdr (Real.sqrt V * (a : ℝ)) (by positivity) 2
            simp only [show 2 * 2 = 4 by norm_num] at hI4
            have hcoeff : ((m : ℝ) * (qp.1 : ℝ) / 2) / V ≤ ((qp.1 / (2 * vl) : ℚ) : ℝ) := by
              push_cast
              calc
                ((m : ℝ) * (qp.1 : ℝ) / 2) / V
                  ≤ ((m : ℝ) * (qp.1 : ℝ) / 2) / ((vl : ℝ) * (m : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (mul_pos hvl_pos hmR) hVl
                _ = (qp.1 : ℝ) / (2 * (vl : ℝ)) := by field_simp [hvl_pos.ne', hmR.ne']
            have hI4_nn : 0 ≤ ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 4 * Real.exp (-(dr : ℝ) * u ^ 2) :=
              intervalIntegral.integral_nonneg (by positivity) (fun u _ => by positivity)
            push_cast at hcoeff ⊢
            exact mul_le_mul hcoeff hI4 hI4_nn (by positivity)
          -- E2: θ^6 term
          have hE2 : V ^ ((3 : ℝ) / 2) * ((Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) *
                ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 6 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) ≤
              ((qp.2 * J / (6 * sl (M : ℚ) * vl ^ 2) * gaussianI dr 6 : ℚ) : ℝ) := by
            have hcv := change_of_var_gauss_pow V (dr : ℝ) 0 (a : ℝ) hV_pos 2
            simp only [mul_zero] at hcv
            have hrew : V ^ ((3 : ℝ) / 2) * ((Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) *
                  ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 6 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) =
                ((Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) / V ^ 2) *
                  ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 6 * Real.exp (-(dr : ℝ) * u ^ 2) := by
              rw [mul_left_comm, hcv]; ring
            rw [hrew]
            have hI6 := intervalIntegral_gauss_le_gaussianI dr hdr (Real.sqrt V * (a : ℝ)) (by positivity) 3
            simp only [show 2 * 3 = 6 by norm_num] at hI6
            have hsl_pos : (0 : ℝ) < (sl (M : ℚ) : ℝ) := by
              have hMge : (1 : ℚ) / (grid : ℚ) ≤ (M : ℚ) := by
                have hM1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (by omega : 1 ≤ M)
                have hg1 : (1 : ℚ) / (grid : ℚ) ≤ 1 := by unfold grid; norm_num
                exact hg1.trans hM1
              exact_mod_cast sl_pos_of_ge (M : ℚ) hMge
            have hsl_le : (sl (M : ℚ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
              have h := sl_le_sqrt (M : ℚ) (by positivity)
              push_cast at h
              exact h.trans (Real.sqrt_le_sqrt hMm)
            have hcoeff : (Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) / V ^ 2 ≤
                ((qp.2 * J / (6 * sl (M : ℚ) * vl ^ 2) : ℚ) : ℝ) := by
              have hV2 : ((vl : ℝ) * (m : ℝ)) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hVl 2
              have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
              push_cast
              calc
                (Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) / V ^ 2
                  ≤ (Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6)) / ((vl : ℝ) * (m : ℝ)) ^ 2 :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hV2
                _ = (qp.2 : ℝ) * (J : ℝ) / (6 * Real.sqrt (m : ℝ) * (vl : ℝ) ^ 2) := by
                    field_simp [hvl_pos.ne', hmR.ne', hsm_pos.ne']
                    rw [Real.sq_sqrt hmR.le]
                    ring
                _ ≤ (qp.2 : ℝ) * (J : ℝ) / (6 * (sl (M : ℚ) : ℝ) * (vl : ℝ) ^ 2) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (by nlinarith [hsl_le, sq_nonneg (vl : ℝ)])
            have hI6_nn : 0 ≤ ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 6 * Real.exp (-(dr : ℝ) * u ^ 2) :=
              intervalIntegral.integral_nonneg (by positivity) (fun u _ => by positivity)
            push_cast at hcoeff ⊢
            exact mul_le_mul hcoeff hI6 hI6_nn (by positivity)
          -- E3: θ^8 term
          have hE3 : V ^ ((3 : ℝ) / 2) * ((((m : ℝ) * (J : ℝ)) ^ 2 / 72) *
                ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 8 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) ≤
              ((J * J / (72 * (M : ℚ) * vl ^ 3) * gaussianI dr 8 : ℚ) : ℝ) := by
            have hcv := change_of_var_gauss_pow V (dr : ℝ) 0 (a : ℝ) hV_pos 3
            simp only [mul_zero] at hcv
            have hrew : V ^ ((3 : ℝ) / 2) * ((((m : ℝ) * (J : ℝ)) ^ 2 / 72) *
                  ∫ theta in (0 : ℝ)..(a : ℝ), theta ^ 8 * Real.exp (-(dr : ℝ) * (V * theta ^ 2))) =
                ((((m : ℝ) * (J : ℝ)) ^ 2 / 72) / V ^ 3) *
                  ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 8 * Real.exp (-(dr : ℝ) * u ^ 2) := by
              rw [mul_left_comm, hcv]; ring
            rw [hrew]
            have hI8 := intervalIntegral_gauss_le_gaussianI dr hdr (Real.sqrt V * (a : ℝ)) (by positivity) 4
            simp only [show 2 * 4 = 8 by norm_num] at hI8
            have hcoeff : (((m : ℝ) * (J : ℝ)) ^ 2 / 72) / V ^ 3 ≤
                ((J * J / (72 * (M : ℚ) * vl ^ 3) : ℚ) : ℝ) := by
              have hV3 : ((vl : ℝ) * (m : ℝ)) ^ 3 ≤ V ^ 3 := pow_le_pow_left₀ (by positivity) hVl 3
              push_cast
              calc
                (((m : ℝ) * (J : ℝ)) ^ 2 / 72) / V ^ 3
                  ≤ (((m : ℝ) * (J : ℝ)) ^ 2 / 72) / ((vl : ℝ) * (m : ℝ)) ^ 3 :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hV3
                _ = (J : ℝ) * (J : ℝ) / (72 * (m : ℝ) * (vl : ℝ) ^ 3) := by
                    field_simp [hvl_pos.ne', hmR.ne']
                _ ≤ (J : ℝ) * (J : ℝ) / (72 * (M : ℝ) * (vl : ℝ) ^ 3) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (by nlinarith [hMm, pow_pos hvl_pos 3])
            have hI8_nn : 0 ≤ ∫ u in (0 : ℝ)..(Real.sqrt V * (a : ℝ)), u ^ 8 * Real.exp (-(dr : ℝ) * u ^ 2) :=
              intervalIntegral.integral_nonneg (by positivity) (fun u _ => by positivity)
            push_cast at hcoeff ⊢
            exact mul_le_mul hcoeff hI8 hI8_nn (by positivity)
          have herr_up := le_up_real (qp.1 / (2 * vl) * gaussianI dr 4 +
            qp.2 * J / (6 * sl (M : ℚ) * vl ^ 2) * gaussianI dr 6 +
            J * J / (72 * (M : ℚ) * vl ^ 3) * gaussianI dr 8)
          push_cast at herr_up hE1 hE2 hE3
          change _ ≤ (err : ℝ) at herr_up
          linarith only [hE1, hE2, hE3, herr_up]
        have hmul_pt := mul_le_mul_of_nonneg_left hint_pt hV32_pos.le
        rw [mul_sub] at hmul_pt
        linarith only [hmul_pt, hmain_val, herr_val]
      -- Combine main arc + exterior tail
      have hvR : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      have htotal : 0 ≤ V ^ ((3 : ℝ) / 2) *
          ∫ theta in (0 : ℝ)..Real.pi,
            2 * (1 - Real.cos theta) * jointPhase (d + 1) m z k theta := by
        rw [← hsplit, mul_add]
        linarith only [hvR, hv_le_raw, hmain_arc, hext_lower]
      exact nonneg_of_mul_nonneg_right htotal hV32_pos

/-- Detilted log-concavity for any `(m, z, k)` covered by a cell with `marginData M U c = some v`, `0 ≤ v`. -/
theorem moderate_cell_lc (M m k : ℕ) (U : Option ℕ) (c : Cell) (v : ℚ) (z : ℝ)
    (hmargin : marginData M U c = some v) (hv : (0 : ℚ) ≤ v)
    (hm : M ≤ m) (hk1 : 1 ≤ k)
    (hU : match U with | none => True | some n => m ≤ n)
    (hzl : ((1 / 3 + 5 * (c.l : ℚ) / (9 * 4096) : ℚ) : ℝ) ≤ z)
    (hzu : z ≤ ((1 / 3 + 5 * (c.u : ℚ) / (9 * 4096) : ℚ) : ℝ))
    (hk : (k : ℝ) = OuterEndpoints.moderateShift m z) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2 := by
  have hint := curvature_integral_nonneg_of_marginData M m k U c v z hmargin hv hm hU hzl hzu hk
  have hz0 : 0 < z := by
    have h13 : (1 / 3 : ℝ) ≤ ((1 / 3 + 5 * (c.l : ℚ) / (9 * 4096) : ℚ) : ℝ) := by
      have hq : (1 / 3 : ℚ) ≤ 1 / 3 + 5 * (c.l : ℚ) / (9 * 4096) :=
        le_add_of_nonneg_right (by positivity)
      have hr : ((1 / 3 : ℚ) : ℝ) ≤ ((1 / 3 + 5 * (c.l : ℚ) / (9 * 4096) : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa using hr
    linarith
  have hmd : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  exact JointFourier.source_lc_of_joint_integral (Nat.log 2 m + 1) m hmd z hz0 k hk1 hint

end

end Swarm.BBFM7.ModerateCurvatureIntegral

#print axioms Swarm.BBFM7.ModerateCurvatureIntegral.outerMean_eq_refMean
#print axioms Swarm.BBFM7.ModerateCurvatureIntegral.moderateShift_eq_refMean_sub
#print axioms Swarm.BBFM7.ModerateCurvatureIntegral.curvature_integral_nonneg_of_marginData
#print axioms Swarm.BBFM7.ModerateCurvatureIntegral.moderate_cell_lc
