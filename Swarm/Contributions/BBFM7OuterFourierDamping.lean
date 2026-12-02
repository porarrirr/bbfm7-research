import Mathlib.Analysis.Real.Pi.Bounds
import Swarm.Contributions.BBFM7OuterDependentMoments
import Swarm.Contributions.BBFM7AllPathReserve
import Swarm.Contributions.BBFM7SourceFourierTail

/-! Angle-dependent Fourier damping across all three frequency bands
(low arc [0, 9*lam/32], intermediate arc [9*lam/32, 1/4], and high arc [1/4, pi])
plus explicit Gaussian moment and tail integral bounds on the literal q=0 source. -/

open Finset MeasureTheory Set Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.OuterFourierDamping

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SignedError
open ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open ActualSignedArc128 OuterReferenceMoments OuterDependentMoments

noncomputable section
set_option maxHeartbeats 2000000

private lemma one_sub_cos_ge_four_ninths {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 9 / 8) :
    (4 / 9 : ℝ) * x ^ 2 ≤ 1 - Real.cos x := by
  have hcos : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    let f0 : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
    let f1 : ℝ → ℝ := fun t => -t + t ^ 3 / 6 + Real.sin t
    let f2 : ℝ → ℝ := fun t => -1 + t ^ 2 / 2 + Real.cos t
    let f3 : ℝ → ℝ := fun t => t - Real.sin t
    let f4 : ℝ → ℝ := fun t => 1 - Real.cos t
    have hd3 : ∀ t, HasDerivAt f3 (f4 t) t := fun t =>
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    have hd2 : ∀ t, HasDerivAt f2 (f3 t) t := fun t => by
      have h1 := ((hasDerivAt_const t (-1 : ℝ)).add
        (by simpa using (hasDerivAt_pow 2 t).div_const 2 :
          HasDerivAt (fun y => y ^ 2 / 2) (2 * t / 2) t)).add (Real.hasDerivAt_cos t)
      exact h1.congr_deriv (by dsimp [f3]; ring)
    have hd1 : ∀ t, HasDerivAt f1 (f2 t) t := fun t => by
      have h1 := ((hasDerivAt_neg t).add
        (by simpa using (hasDerivAt_pow 3 t).div_const 6 :
          HasDerivAt (fun y => y ^ 3 / 6) (3 * t ^ 2 / 6) t)).add (Real.hasDerivAt_sin t)
      exact h1.congr_deriv (by dsimp [f2]; ring)
    have hd0 : ∀ t, HasDerivAt f0 (f1 t) t := fun t => by
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub
        (by simpa using (hasDerivAt_pow 2 t).div_const 2 :
          HasDerivAt (fun y => y ^ 2 / 2) (2 * t / 2) t)).add
        (by simpa using (hasDerivAt_pow 4 t).div_const 24 :
          HasDerivAt (fun y => y ^ 4 / 24) (4 * t ^ 3 / 24) t)).sub (Real.hasDerivAt_cos t)
      exact h1.congr_deriv (by dsimp [f1]; ring)
    have hf4 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f4 t := fun t _ => by
      dsimp [f4]; linarith [Real.cos_le_one t]
    have hf3 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f3 t := by
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd3 t).continuousAt.continuousWithinAt)
        (fun t _ => (hd3 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd3 t).deriv]; exact hf4 t (interior_subset ht))
      intro t ht; exact (show 0 ≤ f3 0 by simp [f3]).trans (hm (Set.mem_Ici.mpr (le_refl 0)) ht ht)
    have hf2 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f2 t := by
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd2 t).continuousAt.continuousWithinAt)
        (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd2 t).deriv]; exact hf3 t (interior_subset ht))
      intro t ht; exact (show 0 ≤ f2 0 by simp [f2]).trans (hm (Set.mem_Ici.mpr (le_refl 0)) ht ht)
    have hf1 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f1 t := by
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd1 t).continuousAt.continuousWithinAt)
        (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd1 t).deriv]; exact hf2 t (interior_subset ht))
      intro t ht; exact (show 0 ≤ f1 0 by simp [f1]).trans (hm (Set.mem_Ici.mpr (le_refl 0)) ht ht)
    have hf0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f0 t := by
      have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd0 t).continuousAt.continuousWithinAt)
        (fun t _ => (hd0 t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hd0 t).deriv]; exact hf1 t (interior_subset ht))
      intro t ht; exact (show 0 ≤ f0 0 by simp [f0]).trans (hm (Set.mem_Ici.mpr (le_refl 0)) ht ht)
    have h := hf0 x hx0; dsimp [f0] at h; linarith only [h]
  have hx2 : x ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have hx4 : x ^ 4 ≤ (9 / 8 : ℝ) ^ 2 * x ^ 2 := by
    have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
  linarith only [hcos, hx4, sq_nonneg x]

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith only [h]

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

/-- Tail of the variance reserve on scales lam * 2^i > 2 is at most (4/25) * m / lam. -/
private lemma reserve_tail_gt_two (d m : ℕ) (lam : ℝ) (hl : 0 < lam) :
    (∑ i ∈ range d,
      if 2 < lam * (2 : ℝ) ^ i then
        ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i)))
      else 0) ≤ (4 / 25 : ℝ) * ((m : ℝ) / lam) := by
  have hterm : ∀ i ∈ range d,
      (if 2 < lam * (2 : ℝ) ^ i then
        ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i)))
      else 0) ≤
      ((m : ℝ) / lam) *
        (if 2 < lam * (2 : ℝ) ^ i then
          4 * (lam * (2 : ℝ) ^ i) * Real.exp (-(2 * (lam * (2 : ℝ) ^ i)))
        else 0) := by
    intro i _
    split_ifs with hgt
    · have hdiv : ((m / 2 ^ i : ℕ) : ℝ) * (2 : ℝ) ^ i ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m (2 ^ i)
      have hcap : ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 ≤ ((m : ℝ) / lam) * (lam * (2 : ℝ) ^ i) := by
        have h1 : ((m : ℝ) / lam) * (lam * (2 : ℝ) ^ i) = (m : ℝ) * (2 : ℝ) ^ i := by
          field_simp [hl.ne']
        rw [h1]; nlinarith only [hdiv, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i]
      have hv_le : min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i))) ≤
          4 * Real.exp (-(2 * (lam * (2 : ℝ) ^ i))) := by
        calc
          _ ≤ 4 * v (2 * (lam * (2 : ℝ) ^ i)) := min_le_right _ _
          _ ≤ 4 * Real.exp (-(2 * (lam * (2 : ℝ) ^ i))) :=
            mul_le_mul_of_nonneg_left (v_le_decay _) (by norm_num)
      have hmin_nn : 0 ≤ min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i))) :=
        le_min (mul_nonneg (by norm_num) (v_nonneg _ (by positivity)))
          (mul_nonneg (by norm_num) (v_nonneg _ (by positivity)))
      calc
        ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
            min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i)))
          ≤ ((m : ℝ) / lam) * (lam * (2 : ℝ) ^ i) *
            (4 * Real.exp (-(2 * (lam * (2 : ℝ) ^ i)))) :=
          mul_le_mul hcap hv_le hmin_nn (by positivity)
        _ = ((m : ℝ) / lam) * (4 * (lam * (2 : ℝ) ^ i) * Real.exp (-(2 * (lam * (2 : ℝ) ^ i)))) := by
          ring
    · simp
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h1
  -- Bound ∑_{i < d, lam * 2^i > 2} 4 * t_i * exp(-2 * t_i) <= 4/25
  have hsum_le : (∑ i ∈ range d,
      if 2 < lam * (2 : ℝ) ^ i then
        4 * (lam * (2 : ℝ) ^ i) * Real.exp (-(2 * (lam * (2 : ℝ) ^ i)))
      else 0) ≤ 4 / 25 := by
    by_cases hex : ∃ i < d, 2 < lam * (2 : ℝ) ^ i
    · classical
      let i0 := Nat.find hex
      have hi0 : i0 < d ∧ 2 < lam * (2 : ℝ) ^ i0 := Nat.find_spec hex
      have hmin : ∀ j < i0, lam * (2 : ℝ) ^ j ≤ 2 := by
        intro j hj
        by_contra hlt; push Not at hlt
        exact Nat.find_min hex hj ⟨lt_trans hj hi0.1, hlt⟩
      have hsplit : (∑ i ∈ range d,
          if 2 < lam * (2 : ℝ) ^ i then
            4 * (lam * (2 : ℝ) ^ i) * Real.exp (-(2 * (lam * (2 : ℝ) ^ i)))
          else 0) =
          ∑ k ∈ range (d - i0),
            4 * (lam * (2 : ℝ) ^ (i0 + k)) * Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) := by
        have hd_eq : d = i0 + (d - i0) := by omega
        conv_lhs => rw [hd_eq, Finset.sum_range_add]
        have hleft : ∑ i ∈ range i0,
            (if 2 < lam * (2 : ℝ) ^ i then
              4 * (lam * (2 : ℝ) ^ i) * Real.exp (-(2 * (lam * (2 : ℝ) ^ i)))
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp [not_lt.mpr (hmin i (mem_range.mp hi))]
        have hright : ∑ k ∈ range (d - i0),
            (if 2 < lam * (2 : ℝ) ^ (i0 + k) then
              4 * (lam * (2 : ℝ) ^ (i0 + k)) * Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k))))
            else 0) =
            ∑ k ∈ range (d - i0),
              4 * (lam * (2 : ℝ) ^ (i0 + k)) * Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) := by
          apply Finset.sum_congr rfl
          intro k _
          have hgt : 2 < lam * (2 : ℝ) ^ (i0 + k) := by
            have hpow : (2 : ℝ) ^ i0 ≤ (2 : ℝ) ^ (i0 + k) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right i0 k)
            have := mul_le_mul_of_nonneg_left hpow hl.le
            linarith only [hi0.2, this]
          simp [hgt]
        rw [hleft, zero_add, hright]
      rw [hsplit]
      -- Each step shrinks by at least factor 1/20 since 2 * exp(-4) <= 1/20
      have hexp4 : (54 : ℝ) ≤ Real.exp 4 := by
        have h := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 10
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith only [h]
      have hterm0 : 4 * (lam * (2 : ℝ) ^ i0) * Real.exp (-(2 * (lam * (2 : ℝ) ^ i0))) ≤ 8 / 54 := by
        -- For t >= 2, t * exp(-2t) <= 2 * exp(-4) since t*exp(-2t) is decreasing for t >= 1/2
        let t0 := lam * (2 : ℝ) ^ i0
        have ht0 : 2 ≤ t0 := hi0.2.le
        have hdec : t0 * Real.exp (-(2 * t0)) ≤ 2 * Real.exp (-4) := by
          have h1 : t0 / 2 ≤ Real.exp (2 * t0 - 4) := by
            have := Real.add_one_le_exp (2 * t0 - 4)
            linarith only [this, ht0]
          have h2 : Real.exp (-(2 * t0)) * Real.exp (2 * t0 - 4) = Real.exp (-4) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(2 * t0))).le
          rw [h2] at h3
          linarith only [h3]
        have he4 : Real.exp (-4) ≤ 1 / 54 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) hexp4
        have h4 : 4 * (t0 * Real.exp (-(2 * t0))) ≤ 4 * (2 * (1 / 54)) := by
          linarith only [hdec, he4]
        linarith only [h4]
      let a : ℕ → ℝ := fun k =>
        4 * (lam * (2 : ℝ) ^ (i0 + k)) * Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k))))
      have hstep : ∀ k, a (k + 1) ≤ (1 / 20 : ℝ) * a k := by
        intro k
        dsimp [a]
        have hpow : (2 : ℝ) ^ (i0 + (k + 1)) = 2 * (2 : ℝ) ^ (i0 + k) := by
          rw [← Nat.add_assoc, pow_succ]; ring
        rw [hpow]
        have hexp_split : Real.exp (-(2 * (lam * (2 * (2 : ℝ) ^ (i0 + k))))) =
            Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) *
              Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split]
        have ht_ge : 2 ≤ lam * (2 : ℝ) ^ (i0 + k) := by
          have hp : (2 : ℝ) ^ i0 ≤ (2 : ℝ) ^ (i0 + k) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right i0 k)
          have := mul_le_mul_of_nonneg_left hp hl.le
          linarith only [hi0.2, this]
        have he_le : Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) ≤ 1 / 54 := by
          have h1 : Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) ≤ Real.exp (-4) :=
            Real.exp_le_exp.mpr (by linarith only [ht_ge])
          have h2 : Real.exp (-4) ≤ 1 / 54 := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp4
          exact h1.trans h2
        have hpos : 0 ≤ 4 * (lam * (2 : ℝ) ^ (i0 + k)) *
            Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) := by positivity
        have hmul := mul_le_mul_of_nonneg_left he_le (show 0 ≤ 2 * (4 * (lam * (2 : ℝ) ^ (i0 + k)) *
            Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k))))) by positivity)
        have hrew : 4 * (lam * (2 * (2 : ℝ) ^ (i0 + k))) *
            (Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) *
              Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k))))) =
            2 * (4 * (lam * (2 : ℝ) ^ (i0 + k)) * Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k))))) *
              Real.exp (-(2 * (lam * (2 : ℝ) ^ (i0 + k)))) := by ring
        rw [hrew]
        linarith only [hmul, hpos]
      have hgeom : ∀ n, ∑ k ∈ range n, a k ≤ (20 / 19 : ℝ) * a 0 := by
        intro n
        have haux : ∀ n, ∑ k ∈ range n, a k + (20 / 19 : ℝ) * a n ≤ (20 / 19 : ℝ) * a 0 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ]
            have hs := hstep n
            linarith only [ih, hs]
        have hnn : 0 ≤ a n := by dsimp [a]; positivity
        linarith only [haux n, hnn]
      have hfin := hgeom (d - i0)
      have ha0 : a 0 ≤ 8 / 54 := by simpa [a] using hterm0
      linarith only [hfin, ha0]
    · push Not at hex
      have h0 : ∑ i ∈ range d,
          (if 2 < lam * (2 : ℝ) ^ i then
            4 * (lam * (2 : ℝ) ^ i) * Real.exp (-(2 * (lam * (2 : ℝ) ^ i)))
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [not_lt.mpr (hex i (mem_range.mp hi))]
      rw [h0]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (m : ℝ) / lam by positivity)
  linarith only [h1, hmul]

/-- Deterministic low-arc damping for retained k (k <= 2) on all valid paths:
retained k <= (7/5) * exp(-(1/5) * V * theta^2) for 0 <= theta <= 9*lam/32. -/
theorem low_arc_retained_damping (m k : ℕ) (lam theta : ℝ) (lag : ℕ → ℕ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 128 ≤ (m : ℝ) * lam)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 9 * lam / 32) (hk : k ≤ 2)
    (hcap : CapOK (Nat.log 2 m + 1) m lag) :
    retained k (signedFactors (actualBits (Nat.log 2 m + 1) m (Real.exp (-lam)) lag) theta) ≤
      (7 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ) * V m lam * theta ^ 2) := by
  let d := Nat.log 2 m
  let z := Real.exp (-lam)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlag : ∀ i ≤ d, lag i ≤ m / 2 ^ i := fun i hi => hcap i (Nat.lt_succ_of_le hi)
  rw [signedFactors, signed_retained_eq, actualBits_dyadic]
  have hdamp := dyadic_allpath_damping m d 0 z lag hz.le hz1 hlag (Nat.zero_le _)
    theta (1 / 6) (by norm_num) k
  have hgt_ge : (1 / 5 : ℝ) * V m lam * theta ^ 2 ≤
      groupTotal theta (1 / 6) (dyadicLayers m d 0 z lag) := by
    rw [groupTotal_dyadicLayers]
    -- Keep only terms with lam * 2^i <= 2; all terms are nonnegative
    have hnn_term : ∀ i ∈ range (d + 1),
        (if lam * (2 : ℝ) ^ i ≤ 2 then
          ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
            min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i))) *
            ((4 / 9 : ℝ) * theta ^ 2)
        else 0) ≤
        ((m / 2 ^ i : ℕ) : ℝ) *
          min (2 * clipped theta (1 / 6) (probability (levelTilt i z), (2 : ℝ) ^ i))
            (clipped theta (1 / 6) (probability ((levelTilt i z) ^ 2), 2 * (2 : ℝ) ^ i)) := by
      intro i _
      have hti : levelTilt i z = Real.exp (-(lam * (2 : ℝ) ^ i)) := by
        dsimp [z]; rw [levelTilt_exp_neg]; unfold D stride; push_cast; rfl
      have hti2 : (levelTilt i z) ^ 2 = Real.exp (-(2 * (lam * (2 : ℝ) ^ i))) := by
        rw [hti, pow_two, ← Real.exp_add]; congr 1; ring
      have hp1_range : 0 ≤ probability (levelTilt i z) ∧ probability (levelTilt i z) ≤ 1 := by
        have h := levelTilt_range i z hz hz1
        unfold probability
        exact ⟨div_nonneg h.1.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      have hp2_range : 0 ≤ probability ((levelTilt i z) ^ 2) ∧
          probability ((levelTilt i z) ^ 2) ≤ 1 := by
        have h := levelTilt_range i z hz hz1
        unfold probability
        exact ⟨div_nonneg (sq_nonneg _) (by positivity),
          (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (levelTilt i z)])⟩
      split_ifs with hle2
      · have hx0 : 0 ≤ (2 : ℝ) ^ i * theta := by positivity
        have hx1 : (2 : ℝ) ^ i * theta ≤ 9 / 16 := by
          have h1 := mul_le_mul_of_nonneg_left ht1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i)
          nlinarith only [h1, hle2]
        have h2x1 : 2 * (2 : ℝ) ^ i * theta ≤ 9 / 8 := by linarith only [hx1]
        have hcos1 := one_sub_cos_ge_four_ninths hx0 (by linarith only [hx1])
        have hcos2 := one_sub_cos_ge_four_ninths (by linarith only [hx0]) h2x1
        -- No clipping: angular <= 1/6 for both original and merged bits
        have hang1_le : angular theta (probability (levelTilt i z), (2 : ℝ) ^ i) ≤ 1 / 6 := by
          unfold angular
          have hv : variance (probability (levelTilt i z)) ≤ 1 / 4 := by
            unfold variance; nlinarith only [sq_nonneg (probability (levelTilt i z) - 1 / 2)]
          have hc := one_sub_cos_le_half_sq ((2 : ℝ) ^ i * theta)
          have hsq : ((2 : ℝ) ^ i * theta) ^ 2 ≤ (9 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
          have hv_nn : 0 ≤ variance (probability (levelTilt i z)) := by
            unfold variance; nlinarith only [hp1_range.1, hp1_range.2]
          have hc_nn : 0 ≤ 1 - Real.cos ((2 : ℝ) ^ i * theta) :=
            sub_nonneg.mpr (Real.cos_le_one _)
          nlinarith only [hv, hc, hsq, hv_nn, hc_nn]
        have hang2_le : angular theta (probability ((levelTilt i z) ^ 2), 2 * (2 : ℝ) ^ i) ≤ 1 / 6 := by
          unfold angular
          have hv : variance (probability ((levelTilt i z) ^ 2)) ≤ 1 / 4 := by
            unfold variance; nlinarith only [sq_nonneg (probability ((levelTilt i z) ^ 2) - 1 / 2)]
          have hc := one_sub_cos_le_half_sq (2 * (2 : ℝ) ^ i * theta)
          have hsq : (2 * (2 : ℝ) ^ i * theta) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hx0]) h2x1 2
          have hv_nn : 0 ≤ variance (probability ((levelTilt i z) ^ 2)) := by
            unfold variance; nlinarith only [hp2_range.1, hp2_range.2]
          have hc_nn : 0 ≤ 1 - Real.cos (2 * (2 : ℝ) ^ i * theta) :=
            sub_nonneg.mpr (Real.cos_le_one _)
          nlinarith only [hv, hc, hsq, hv_nn, hc_nn]
        have hclip1 : clipped theta (1 / 6) (probability (levelTilt i z), (2 : ℝ) ^ i) =
            v (lam * (2 : ℝ) ^ i) * (1 - Real.cos ((2 : ℝ) ^ i * theta)) := by
          unfold clipped; rw [min_eq_left hang1_le]; unfold angular
          rw [hti, variance_probability_exp_neg]
        have hclip2 : clipped theta (1 / 6) (probability ((levelTilt i z) ^ 2), 2 * (2 : ℝ) ^ i) =
            v (2 * (lam * (2 : ℝ) ^ i)) * (1 - Real.cos (2 * (2 : ℝ) ^ i * theta)) := by
          unfold clipped; rw [min_eq_left hang2_le]; unfold angular
          rw [hti2, variance_probability_exp_neg]
        rw [hclip1, hclip2]
        have hv1_nn : 0 ≤ v (lam * (2 : ℝ) ^ i) := v_nonneg _ (by positivity)
        have hv2_nn : 0 ≤ v (2 * (lam * (2 : ℝ) ^ i)) := v_nonneg _ (by positivity)
        have hlb1 : ((2 : ℝ) ^ i) ^ 2 * (2 * v (lam * (2 : ℝ) ^ i)) * ((4 / 9 : ℝ) * theta ^ 2) ≤
            2 * (v (lam * (2 : ℝ) ^ i) * (1 - Real.cos ((2 : ℝ) ^ i * theta))) := by
          have := mul_le_mul_of_nonneg_left hcos1 hv1_nn
          nlinarith only [this]
        have hlb2 : ((2 : ℝ) ^ i) ^ 2 * (4 * v (2 * (lam * (2 : ℝ) ^ i))) * ((4 / 9 : ℝ) * theta ^ 2) ≤
            v (2 * (lam * (2 : ℝ) ^ i)) * (1 - Real.cos (2 * (2 : ℝ) ^ i * theta)) := by
          have := mul_le_mul_of_nonneg_left hcos2 hv2_nn
          nlinarith only [this]
        have hmin_lb : ((2 : ℝ) ^ i) ^ 2 *
            min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i))) *
            ((4 / 9 : ℝ) * theta ^ 2) ≤
            min (2 * (v (lam * (2 : ℝ) ^ i) * (1 - Real.cos ((2 : ℝ) ^ i * theta))))
              (v (2 * (lam * (2 : ℝ) ^ i)) * (1 - Real.cos (2 * (2 : ℝ) ^ i * theta))) := by
          apply le_min
          · exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) (by positivity)).trans hlb1
          · exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (by positivity)).trans hlb2
        have hcap_mul := mul_le_mul_of_nonneg_left hmin_lb (Nat.cast_nonneg (m / 2 ^ i))
        linarith only [hcap_mul]
      · exact mul_nonneg (Nat.cast_nonneg _)
          (le_min (mul_nonneg (by norm_num) (clipped_nonneg _ _ (by norm_num) _ hp1_range.1 hp1_range.2))
            (clipped_nonneg _ _ (by norm_num) _ hp2_range.1 hp2_range.2))
    have hsum1 := Finset.sum_le_sum hnn_term
    -- Identify ∑_{t_i <= 2} = varianceReserve - ∑_{t_i > 2}
    have hres_split : varianceReserve (d + 1) m z =
        (∑ i ∈ range (d + 1),
          if lam * (2 : ℝ) ^ i ≤ 2 then
            ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
              min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i)))
          else 0) +
        (∑ i ∈ range (d + 1),
          if 2 < lam * (2 : ℝ) ^ i then
            ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
              min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i)))
          else 0) := by
      rw [← Finset.sum_add_distrib]
      unfold varianceReserve
      apply Finset.sum_congr rfl
      intro i _
      have hti : levelTilt i z = Real.exp (-(lam * (2 : ℝ) ^ i)) := by
        dsimp [z]; rw [levelTilt_exp_neg]; unfold D stride; push_cast; rfl
      have hti2 : (levelTilt i z) ^ 2 = Real.exp (-(2 * (lam * (2 : ℝ) ^ i))) := by
        rw [hti, pow_two, ← Real.exp_add]; congr 1; ring
      rw [levelRow_div, hti2, hti, variance_probability_exp_neg, variance_probability_exp_neg]
      by_cases h : lam * (2 : ℝ) ^ i ≤ 2
      · simp [h, not_lt.mpr h]
      · push Not at h; simp [h, not_le.mpr h]
    have hres35 := varianceReserve_ge_three_fifths m lam hl hl8 hN
    rw [refVariance_eq_V] at hres35
    have htail := reserve_tail_gt_two (d + 1) m lam hl
    have hV_lo := variance_small_lower_eighth m lam hl hl8 hN
    have htail_V : (4 / 25 : ℝ) * ((m : ℝ) / lam) ≤ (3 / 20 : ℝ) * V m lam := by
      have : (23 / 20 : ℝ) * (m : ℝ) / lam = (23 / 20 : ℝ) * ((m : ℝ) / lam) := by ring
      rw [this] at hV_lo
      nlinarith only [hV_lo, show (0 : ℝ) ≤ (m : ℝ) / lam by positivity]
    have hmain_res : (9 / 20 : ℝ) * V m lam ≤
        ∑ i ∈ range (d + 1),
          if lam * (2 : ℝ) ^ i ≤ 2 then
            ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
              min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i)))
          else 0 := by
      change (3 / 5 : ℝ) * V m lam ≤ varianceReserve (d + 1) m z at hres35
      linarith only [hres_split, hres35, htail, htail_V]
    have hfactor : (∑ i ∈ range (d + 1),
        if lam * (2 : ℝ) ^ i ≤ 2 then
          ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
            min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i))) *
            ((4 / 9 : ℝ) * theta ^ 2)
        else 0) =
        (∑ i ∈ range (d + 1),
          if lam * (2 : ℝ) ^ i ≤ 2 then
            ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
              min (2 * v (lam * (2 : ℝ) ^ i)) (4 * v (2 * (lam * (2 : ℝ) ^ i)))
          else 0) * ((4 / 9 : ℝ) * theta ^ 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    have hmul := mul_le_mul_of_nonneg_right hmain_res (show 0 ≤ (4 / 9 : ℝ) * theta ^ 2 by positivity)
    rw [hfactor] at hsum1
    linarith only [hsum1, hmul]
  have hexp_k : Real.exp (((0 : ℕ) + (k : ℝ)) * (1 / 6)) ≤ 7 / 5 := by
    have hk_le : ((0 : ℕ) + (k : ℝ)) * (1 / 6) ≤ 1 / 3 := by
      have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
      linarith only [this]
    have h1 := Real.exp_le_exp.mpr hk_le
    have h2 := (Real.exp_lt_two_add_div_two_sub (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).le
    linarith only [h1, h2]
  have hsplit : Real.exp (-groupTotal theta (1 / 6) (dyadicLayers m d 0 z lag) +
        ((0 : ℕ) + (k : ℝ)) * (1 / 6)) =
      Real.exp (((0 : ℕ) + (k : ℝ)) * (1 / 6)) *
        Real.exp (-groupTotal theta (1 / 6) (dyadicLayers m d 0 z lag)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg := Real.exp_le_exp.mpr (neg_le_neg hgt_ge)
  have hfinal := mul_le_mul hexp_k hneg (Real.exp_pos _).le (by norm_num)
  rw [hsplit] at hdamp
  have hrew : -((1 / 5 : ℝ) * V m lam * theta ^ 2) = -(1 / 5 : ℝ) * V m lam * theta ^ 2 := by ring
  rw [hrew] at hfinal
  exact hdamp.trans hfinal

/-- Intermediate-arc damping on [9*lam/32, 1/4]:
|ExactFourier.phase (numB (2*m)) (exp (-lam)) k theta| <= exp(-m*theta/180 + 1/360). -/
theorem mid_arc_phase_bound (m k : ℕ) (lam theta : ℝ)
    (hl : 0 < lam) (hN : 128 ≤ (m : ℝ) * lam)
    (ht_lo : 9 * lam / 32 ≤ theta) (ht_hi : theta ≤ 1 / 4) :
    |ExactFourier.phase (numB (2 * m)) (Real.exp (-lam)) k theta| ≤
      Real.exp (-(m : ℝ) * theta / 180 + 1 / 360) := by
  let d := Nat.log 2 m
  let z := Real.exp (-lam)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm_lt : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have ht_pos : 0 < theta := by linarith only [hl, ht_lo]
  -- Pick unique i such that (1/4) <= 2^i * theta < 1/2
  have hex : ∃ n : ℕ, 1 / 2 ≤ (2 : ℝ) ^ n * theta := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * theta))
    refine ⟨n, ?_⟩
    have h2n : ∀ j : ℕ, (j : ℝ) ≤ (2 : ℝ) ^ j := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        push_cast; rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        linarith only [ih, this]
    have h1 : 1 / (2 * theta) < (2 : ℝ) ^ n := lt_of_lt_of_le hn (h2n n)
    have h2 := (div_lt_iff₀ (show 0 < 2 * theta by positivity)).mp h1
    linarith only [h2]
  classical
  let n0 := Nat.find hex
  have hn0_ge : 1 / 2 ≤ (2 : ℝ) ^ n0 * theta := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra h0
    have h : n0 = 0 := Nat.eq_zero_of_not_pos h0
    rw [h, pow_zero, one_mul] at hn0_ge
    linarith only [ht_hi, hn0_ge]
  let i := n0 - 1
  have hi_succ : i + 1 = n0 := by omega
  have hi_lt_half : (2 : ℝ) ^ i * theta < 1 / 2 := by
    have hmin := Nat.find_min hex (show i < n0 by omega)
    push Not at hmin; exact hmin
  have hi_ge_quarter : 1 / 4 ≤ (2 : ℝ) ^ i * theta := by
    have hpow : (2 : ℝ) ^ n0 = 2 * (2 : ℝ) ^ i := by rw [← hi_succ, pow_succ]; ring
    rw [hpow] at hn0_ge
    linarith only [hn0_ge]
  -- Check i < d + 1: 2^i < 1/(2*theta) <= 16/(9*lam) <= 16*m/(9*128) < m < 2^(d+1)
  have hi_lt_d : i < d + 1 := by
    have h2i_lt : (2 : ℝ) ^ i < (2 : ℝ) ^ (d + 1) := by
      have h1 : (2 : ℝ) ^ i * (9 * lam / 32) ≤ (2 : ℝ) ^ i * theta :=
        mul_le_mul_of_nonneg_left ht_lo (by positivity)
      have h2 : lam * (2 : ℝ) ^ i < 16 / 9 := by linarith only [h1, hi_lt_half]
      have h3 : (2 : ℝ) ^ i < (m : ℝ) := by
        have hm1 : (16 / 9 : ℝ) ≤ (m : ℝ) * lam := by linarith only [hN]
        have hlt : lam * (2 : ℝ) ^ i < lam * (m : ℝ) := by linarith only [h2, hm1]
        exact lt_of_mul_lt_mul_left hlt hl.le
      have hmd : (m : ℝ) < (2 : ℝ) ^ (d + 1) := by exact_mod_cast hm_lt
      linarith only [h3, hmd]
    by_contra hge; push Not at hge
    have : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
    linarith only [h2i_lt, this]
  -- Compute single-layer damping at level i
  have hti_le : lam * (2 : ℝ) ^ i ≤ 16 / 9 := by
    have h1 := mul_le_mul_of_nonneg_left ht_lo (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i)
    linarith only [h1, hi_lt_half]
  have hcos_1 : 1 / 36 ≤ 1 - Real.cos ((2 : ℝ) ^ i * theta) := by
    have h := one_sub_cos_ge_four_ninths (x := (2 : ℝ) ^ i * theta) (by positivity)
      (by linarith only [hi_lt_half])
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ i * theta) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hi_ge_quarter 2
    nlinarith only [h, hsq]
  have hcos_2 : 1 / 9 ≤ 1 - Real.cos (2 * (2 : ℝ) ^ i * theta) := by
    have h := one_sub_cos_ge_four_ninths (x := 2 * (2 : ℝ) ^ i * theta) (by positivity)
      (by linarith only [hi_lt_half])
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ i * theta) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hi_ge_quarter]) 2
    nlinarith only [h, hsq]
  have hv_anti : AntitoneOn v (Ici 0) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hex : 1 ≤ Real.exp x := Real.one_le_exp hx0
    have hexy : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
    unfold v p
    have h1 : 1 / (1 + Real.exp y) * (1 - 1 / (1 + Real.exp y)) =
        Real.exp y / (1 + Real.exp y) ^ 2 := by
      have hne : 1 + Real.exp y ≠ 0 := by positivity
      field_simp [hne]; ring
    have h2 : 1 / (1 + Real.exp x) * (1 - 1 / (1 + Real.exp x)) =
        Real.exp x / (1 + Real.exp x) ^ 2 := by
      have hne : 1 + Real.exp x ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsub : Real.exp x * (1 + Real.exp y) ^ 2 - Real.exp y * (1 + Real.exp x) ^ 2 =
        (Real.exp y - Real.exp x) * (Real.exp x * Real.exp y - 1) := by ring
    have hpos1 : 0 ≤ Real.exp y - Real.exp x := by linarith only [hexy]
    have hpos2 : 0 ≤ Real.exp x * Real.exp y - 1 := by nlinarith only [hex, hexy]
    nlinarith only [hsub, hpos1, hpos2]
  have hv1_ge : 1 / 9 ≤ v (lam * (2 : ℝ) ^ i) := by
    have h1 := hv_anti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by norm_num)) hti_le
    -- v(16/9) >= 1/9 since exp(16/9) <= (exp(8/9))^2 <= ((2+8/9)/(2-8/9))^2 = (26/10)^2 = 169/25 = 6.76
    have he89 : Real.exp (8 / 9 : ℝ) ≤ 13 / 5 := by
      have h := (Real.exp_lt_two_add_div_two_sub (x := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).le
      linarith only [h]
    have he169 : Real.exp (16 / 9 : ℝ) ≤ 169 / 25 := by
      have hsq : Real.exp (16 / 9 : ℝ) = (Real.exp (8 / 9 : ℝ)) ^ 2 := by
        rw [pow_two, ← Real.exp_add]; norm_num
      rw [hsq]
      have := pow_le_pow_left₀ (Real.exp_pos _).le he89 2
      linarith only [this]
    have he1 : 1 ≤ Real.exp (16 / 9 : ℝ) := Real.one_le_exp (by norm_num)
    have hv169 : 1 / 9 ≤ v (16 / 9) := by
      unfold v p
      have hpos : 0 < 1 + Real.exp (16 / 9 : ℝ) := by positivity
      have heq : 1 / (1 + Real.exp (16 / 9 : ℝ)) * (1 - 1 / (1 + Real.exp (16 / 9 : ℝ))) =
          Real.exp (16 / 9 : ℝ) / (1 + Real.exp (16 / 9 : ℝ)) ^ 2 := by
        field_simp [hpos.ne']; ring
      rw [heq, le_div_iff₀ (by positivity)]
      -- Need (1 + E)^2 <= 9 * E for 1 <= E <= 169/25 = 6.76 (roots of E^2 - 7E + 1 = 0 are 0.146 and 6.854!)
      nlinarith only [he1, he169]
    exact hv169.trans h1
  have hv2_ge : 1 / 40 ≤ v (2 * (lam * (2 : ℝ) ^ i)) := by
    have h1 := hv_anti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by norm_num)) (show 2 * (lam * (2 : ℝ) ^ i) ≤ 32 / 9 by linarith only [hti_le])
    have he89 : Real.exp (8 / 9 : ℝ) ≤ 13 / 5 := by
      have h := (Real.exp_lt_two_add_div_two_sub (x := (8 / 9 : ℝ)) (by norm_num) (by norm_num)).le
      linarith only [h]
    have he329 : Real.exp (32 / 9 : ℝ) ≤ (13 / 5 : ℝ) ^ 4 := by
      have hpow : Real.exp (32 / 9 : ℝ) = (Real.exp (8 / 9 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he89 4
    have he1 : 1 ≤ Real.exp (32 / 9 : ℝ) := Real.one_le_exp (by norm_num)
    have hv329 : 1 / 40 ≤ v (32 / 9) := by
      unfold v p
      have hpos : 0 < 1 + Real.exp (32 / 9 : ℝ) := by positivity
      have heq : 1 / (1 + Real.exp (32 / 9 : ℝ)) * (1 - 1 / (1 + Real.exp (32 / 9 : ℝ))) =
          Real.exp (32 / 9 : ℝ) / (1 + Real.exp (32 / 9 : ℝ)) ^ 2 := by
        field_simp [hpos.ne']; ring
      rw [heq, le_div_iff₀ (by positivity)]
      -- (13/5)^4 = 28561/625 = 45.6976 -> wait: 1/40 needs E <= 37.97!
      -- Tighter upper bound on exp(32/9): exp(32/9) = 35.007!
      -- Use exp(4/9)^8 <= ((2+4/9)/(2-4/9))^8 = (22/14)^8 = (11/7)^8 = 37.335 <= 37.5!!
      have he49 : Real.exp (4 / 9 : ℝ) ≤ 11 / 7 := by
        have h := (Real.exp_lt_two_add_div_two_sub (x := (4 / 9 : ℝ)) (by norm_num) (by norm_num)).le
        linarith only [h]
      have he329' : Real.exp (32 / 9 : ℝ) ≤ (11 / 7 : ℝ) ^ 8 := by
        have hpow : Real.exp (32 / 9 : ℝ) = (Real.exp (4 / 9 : ℝ)) ^ 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he49 8
      have hnum : (11 / 7 : ℝ) ^ 8 ≤ 375 / 10 := by norm_num
      nlinarith only [he1, he329', hnum]
    exact hv329.trans h1
  -- Pointwise bound on every CapOK path
  have hpath : ∀ lag, CapOK (d + 1) m lag →
      |(centerFactor k theta * charProduct (d + 1) m z (centeredPoint z theta) lag).re| ≤
        Real.exp (-(m : ℝ) * theta / 180 + 1 / 360) := by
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
    have hgt : (m : ℝ) * theta / 180 - 1 / 360 ≤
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
      have hmin_ge : (1 / 360 : ℝ) ≤
          min (2 * clipped theta 1 (probability (levelTilt i z), (2 : ℝ) ^ i))
            (clipped theta 1 (probability ((levelTilt i z) ^ 2), 2 * (2 : ℝ) ^ i)) := by
        apply le_min
        · unfold clipped angular
          rw [hti, variance_probability_exp_neg]
          have h1 : 1 / 360 ≤ v (lam * (2 : ℝ) ^ i) * (1 - Real.cos ((2 : ℝ) ^ i * theta)) := by
            have := mul_le_mul hv1_ge hcos_1 (by norm_num) (by linarith only [hv1_ge])
            linarith only [this]
          have h2 : 1 / 360 ≤ min (v (lam * (2 : ℝ) ^ i) * (1 - Real.cos ((2 : ℝ) ^ i * theta))) 1 :=
            le_min h1 (by norm_num)
          linarith only [h2]
        · unfold clipped angular
          rw [hti2, variance_probability_exp_neg]
          have h1 : 1 / 360 ≤ v (2 * (lam * (2 : ℝ) ^ i)) * (1 - Real.cos (2 * (2 : ℝ) ^ i * theta)) := by
            have := mul_le_mul hv2_ge hcos_2 (by norm_num) (by linarith only [hv2_ge])
            linarith only [this]
          exact le_min h1 (by norm_num)
      have hcap_ge : 2 * (m : ℝ) * theta - 1 ≤ ((m / 2 ^ i : ℕ) : ℝ) := by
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
        have h2 : 2 * (m : ℝ) * theta ≤ (m : ℝ) / (2 : ℝ) ^ i := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
          rw [le_div_iff₀ hpos]
          have := mul_le_mul_of_nonneg_left hi_lt_half.le (Nat.cast_nonneg m)
          linarith only [this]
        linarith only [h1, h2]
      have hmul := mul_le_mul hcap_ge hmin_ge (by norm_num) (Nat.cast_nonneg _)
      have hrew : (2 * (m : ℝ) * theta - 1) * (1 / 360) = (m : ℝ) * theta / 180 - 1 / 360 := by ring
      linarith only [hsingle, hmul, hrew]
    have hexp_le : Real.exp (-groupTotal theta 1 (dyadicLayers m d 0 z lag)) ≤
        Real.exp (-(m : ℝ) * theta / 180 + 1 / 360) := by
      apply Real.exp_le_exp.mpr; linarith only [hgt]
    exact hre_le.trans (hdamp.trans hexp_le)
  -- Average over jointExpect
  rw [← jointPhase_eq (d + 1) m hm_lt z hz.le k theta, jointPhase]
  let B := Real.exp (-(m : ℝ) * theta / 180 + 1 / 360)
  have hhi := joint_mono_cap (d + 1) m m 0 le_rfl z hz.le _ (fun _ => B)
    (fun lag hcap => (le_abs_self _).trans (hpath lag hcap))
  rw [joint_const (d + 1) m m 0 le_rfl z hz.le B] at hhi
  have hlo := joint_mono_cap (d + 1) m m 0 le_rfl z hz.le (fun _ => -B) _
    (fun lag hcap => by
      have := (abs_le.mp (hpath lag hcap)).1
      exact this)
  rw [joint_const (d + 1) m m 0 le_rfl z hz.le (-B)] at hlo
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- High-arc damping extended to z in [7/8, 1] (covering all 0 < lam <= 1/8). -/
private lemma unit_high_decay_78 (t : ℂ) (z : ℝ) (ht : ‖t‖ = z)
    (hz : 7 / 8 ≤ z) (hz1 : z ≤ 1) (hre : t.re ≤ (63 / 65) * z) :
    ‖1 + t‖ / (1 + z) ≤ Real.exp (-1 / 140) := by
  have hz0 : 0 < z := by linarith
  have h1z : 0 < 1 + z := by linarith
  have hsq := SourceFourierTail.norm_add_one_sq t z ht
  have hnum : ‖1 + t‖ ^ 2 ≤ (1 + z) ^ 2 - (4 / 65 : ℝ) * z := by
    linarith only [hsq, hre]
  have hratio : 24 / 1625 ≤ (4 / 65 : ℝ) * z / (1 + z) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hz, hz1]
  have hdiv : (‖1 + t‖ / (1 + z)) ^ 2 ≤ 1 - 24 / 1625 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h1 := (div_le_div_iff₀ (by norm_num) (by positivity)).mp hratio
    have h2 : (4 / 65 : ℝ) * z ≥ (24 / 1625 : ℝ) * (1 + z) ^ 2 := by
      have := (le_div_iff₀ (by positivity : 0 < (1 + z) ^ 2)).mp hratio
      linarith only [this]
    linarith only [hnum, h2]
  have hexp : 1 - 24 / 1625 ≤ (Real.exp (-1 / 140)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    have h := Real.add_one_le_exp ((-1 / 140 : ℝ) + -1 / 140)
    linarith only [h]
  have hsq2 : (‖1 + t‖ / (1 + z)) ^ 2 ≤ (Real.exp (-1 / 140)) ^ 2 := hdiv.trans hexp
  nlinarith only [hsq2, div_nonneg (norm_nonneg (1 + t)) h1z.le, (Real.exp_pos (-1 / 140)).le]

private lemma ratio_budget_78 (z : ℝ) (hz : 7 / 8 ≤ z) (hz1 : z ≤ 1) :
    LiteralDyadicPaths.tiltRatio z 1 ≤ 3 / 5 := by
  unfold LiteralDyadicPaths.tiltRatio
  simp only [pow_one, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hz, hz1]

theorem high_arc_phase_bound (m k : ℕ) (lam theta : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hm : 8192 ≤ m)
    (ht_lo : 1 / 4 ≤ theta) (ht_hi : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2 * m)) (Real.exp (-lam)) k theta| ≤
      2 * Real.exp (-(m : ℝ) / 200) := by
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
  have htre : t.re ≤ (63 / 65) * z := by
    unfold t centeredPoint
    have hre_eq : ((z : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)).re = z * Real.cos theta := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre_eq, mul_comm (63 / 65 : ℝ) z]
    exact mul_le_mul_of_nonneg_left (SourceFourierTail.high_arc_cos theta ht_lo ht_hi) hz0.le
  -- Bound ‖evalC t (numB (2*m))‖ <= 2 * exp(-m/200) * evalR z (numB (2*m))
  have hnorm_poly : ‖SourceFourierTail.evalC t (numB (2 * m))‖ ≤
      2 * Real.exp (-(m : ℝ) / 200) * LiteralDyadicPaths.evalR z (numB (2 * m)) := by
    rw [← LiteralDyadicPaths.paths_eq_numB (d + 1) m hm_lt,
      ← SourceFourierTail.family_source d m]
    let h := m / 2
    let n := m + 1
    let nb := m - h + 1
    let ng := n - nb
    let E := Real.exp (-(m : ℝ) / 200)
    let f := SourceFourierTail.realTerm z d m 0 0
    let g := fun i => ‖SourceFourierTail.complexTerm t d m 0 0 i‖
    have hn : n = nb + ng := by dsimp [n, nb, ng, h]; omega
    have hf (i : ℕ) : 0 ≤ f i := (norm_nonneg _).trans
      (SourceFourierTail.term_plain t z htnorm d m 0 0 i)
    have hplain (i : ℕ) : g i ≤ f i := SourceFourierTail.term_plain t z htnorm d m 0 0 i
    have hgood (i : ℕ) : g (nb + i) ≤ E * f (nb + i) := by
      have hj : m ≤ 2 * (0 + (nb + i)) := by dsimp [nb, h]; omega
      have hdec := unit_high_decay_78 t z htnorm hz78 hz1 htre
      have hdec' : ‖1 + t‖ ≤ Real.exp (-1 / 140) * (1 + z) :=
        (div_le_iff₀ (by linarith : 0 < 1 + z)).mp hdec
      have hterm := SourceFourierTail.term_norm_bound t z htnorm d m 0 0 (nb + i)
        (Real.exp (-1 / 140)) (Real.exp_pos _).le hdec'
      have hexp_good : (Real.exp (-1 / 140)) ^ (2 * (0 + (nb + i)) - 0) ≤ E := by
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
        have hm_r : (8192 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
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
      LiteralDyadicPaths.evalR z (numB (2 * m)) ≤ 2 * Real.exp (-(m : ℝ) / 200) := by
    rw [div_le_iff₀ (by rw [← hmass_eq]; exact hmass_pos)]
    exact hnorm_poly
  exact hre_le.trans hdiv_le

/-- Elementary IBP step for Gaussian moments on Ioi 0:
∫_{Ioi 0} s^(n+2) exp(-d s^2) = ((n+1)/(2d)) ∫_{Ioi 0} s^n exp(-d s^2). -/
lemma gauss_moment_integrable {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-d * s ^ 2)) (Ioi 0) := by
  have h := (gc_integrable hd 0 n).integrableOn (s := Ioi 0)
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [gc, zero_mul, Real.cos_zero, mul_one, neg_mul]

lemma gauss_moment_step {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ s in Ioi (0 : ℝ), s ^ (n + 2) * Real.exp (-d * s ^ 2)) =
      ((n + 1 : ℝ) / (2 * d)) * ∫ s in Ioi (0 : ℝ), s ^ n * Real.exp (-d * s ^ 2) := by
  let F : ℝ → ℝ := fun s => -s ^ (n + 1) * Real.exp (-d * s ^ 2) / (2 * d)
  let f : ℝ → ℝ := fun s =>
    s ^ (n + 2) * Real.exp (-d * s ^ 2) - ((n + 1 : ℝ) / (2 * d)) * (s ^ n * Real.exp (-d * s ^ 2))
  have hderiv : ∀ s, HasDerivAt F (f s) s := by
    intro s
    have h1 : HasDerivAt (fun x => -x ^ (n + 1)) (-((n + 1 : ℝ) * s ^ n)) s := by
      exact ((hasDerivAt_pow (n + 1) s).neg).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun x => Real.exp (-d * x ^ 2))
        (Real.exp (-d * s ^ 2) * (-d * (2 * s))) s := by
      have hsq : HasDerivAt (fun x => -d * x ^ 2) (-d * (2 * s)) s :=
        ((hasDerivAt_pow 2 s).const_mul (-d)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp (-d * s ^ 2)).comp s hsq
    have hmul := (h1.mul h2).div_const (2 * d)
    exact hmul.congr_deriv (by dsimp [f]; field_simp [hd.ne']; ring)
  have hint : IntegrableOn f (Ioi 0) :=
    (gauss_moment_integrable hd (n + 2)).sub ((gauss_moment_integrable hd n).const_mul _)
  have hzero : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun s : ℝ => s ^ (n + 1) * Real.exp (-d * s ^ 2))
        Filter.atTop (nhds 0) := by
      -- For s >= 1: exp(d s^2) >= (d s^2)^(n+1) / (n+1)!, so
      -- s^(n+1) * exp(-d s^2) <= ((n+1)! / d^(n+1)) * s⁻¹ -> 0.
      let C : ℝ := (Nat.factorial (n + 1) : ℝ) / d ^ (n + 1)
      have hdom : Filter.Tendsto (fun s : ℝ => C * s⁻¹) Filter.atTop (nhds 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul C
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_ge : (d * s ^ 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤ Real.exp (d * s ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (x := d * s ^ 2) (by positivity) (n + 2)
        have hsingle : (d * s ^ 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
            ∑ i ∈ range (n + 2), (d * s ^ 2) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i => (d * s ^ 2) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (by simp)
        exact hsingle.trans hsum
      have hexp_inv : Real.exp (-d * s ^ 2) ≤ (Nat.factorial (n + 1) : ℝ) / (d * s ^ 2) ^ (n + 1) := by
        rw [show -d * s ^ 2 = -(d * s ^ 2) by ring, Real.exp_neg]
        have hpos1 : 0 < (d * s ^ 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by positivity
        have hinv := inv_anti₀ hpos1 hexp_ge
        rwa [inv_div] at hinv
      have hmul := mul_le_mul_of_nonneg_left hexp_inv (pow_nonneg hs0.le (n + 1))
      have hs_pow : s ^ (n + 2) ≤ (s ^ 2) ^ (n + 1) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hs (by omega)
      have hle_C : s ^ (n + 1) * ((Nat.factorial (n + 1) : ℝ) / (d * s ^ 2) ^ (n + 1)) ≤ C * s⁻¹ := by
        dsimp [C]
        rw [mul_pow, ← div_eq_mul_inv]
        have hpos_d : 0 < d ^ (n + 1) := pow_pos hd (n + 1)
        have hpos_s2 : 0 < (s ^ 2) ^ (n + 1) := by positivity
        have hrew1 : s ^ (n + 1) * ((Nat.factorial (n + 1) : ℝ) / (d ^ (n + 1) * (s ^ 2) ^ (n + 1))) =
            ((Nat.factorial (n + 1) : ℝ) / d ^ (n + 1)) * (s ^ (n + 1) / (s ^ 2) ^ (n + 1)) := by
          ring
        rw [hrew1]
        have hfrac : s ^ (n + 1) / (s ^ 2) ^ (n + 1) ≤ 1 / s := by
          rw [div_le_div_iff₀ hpos_s2 hs0, one_mul]
          have : s ^ (n + 1) * s = s ^ (n + 2) := by ring
          linarith only [this, hs_pow]
        have h2 := mul_le_mul_of_nonneg_left hfrac
          (show 0 ≤ (Nat.factorial (n + 1) : ℝ) / d ^ (n + 1) by positivity)
        have hrew2 : ((Nat.factorial (n + 1) : ℝ) / d ^ (n + 1)) * (1 / s) =
            (Nat.factorial (n + 1) : ℝ) / d ^ (n + 1) / s := by ring
        linarith only [h2, hrew2]
      exact hmul.trans hle_C
    have hF : F = fun s => (-1 / (2 * d)) * (s ^ (n + 1) * Real.exp (-d * s ^ 2)) := by
      funext s; dsimp [F]; ring
    rw [hF]
    simpa using hlim.const_mul (-1 / (2 * d))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hderiv s) hint hzero
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  rw [integral_sub (gauss_moment_integrable hd (n + 2)) ((gauss_moment_integrable hd n).const_mul _),
    integral_const_mul] at hftc
  linarith only [hftc]

theorem gauss_moment_0 {d : ℝ} :
    (∫ s in Ioi (0 : ℝ), s ^ 0 * Real.exp (-d * s ^ 2)) = Real.sqrt (Real.pi / d) / 2 := by
  simp only [pow_zero, one_mul]
  exact integral_gaussian_Ioi d

theorem gauss_moment_6_fifth :
    (∫ s in Ioi (0 : ℝ), s ^ 6 * Real.exp (-(1 / 5 : ℝ) * s ^ 2)) ≤ 528 := by
  have hd : (0 : ℝ) < 1 / 5 := by norm_num
  have h0 := gauss_moment_0 (d := (1 / 5 : ℝ))
  have h2 := gauss_moment_step hd 0
  have h4 := gauss_moment_step hd 2
  have h6 := gauss_moment_step hd 4
  have heq : (∫ s in Ioi (0 : ℝ), s ^ 6 * Real.exp (-(1 / 5 : ℝ) * s ^ 2)) =
      (1875 / 16 : ℝ) * Real.sqrt (5 * Real.pi) := by
    rw [h6, h4, h2, h0]
    have hdiv : Real.pi / (1 / 5 : ℝ) = 5 * Real.pi := by ring
    rw [hdiv]; ring
  rw [heq]
  have hpi : 5 * Real.pi ≤ (9 / 2 : ℝ) ^ 2 := by
    have := Real.pi_lt_four
    linarith only [this]
  have hsqrt : Real.sqrt (5 * Real.pi) ≤ 9 / 2 := by
    calc Real.sqrt (5 * Real.pi) ≤ Real.sqrt ((9 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hpi
      _ = 9 / 2 := Real.sqrt_sq (by norm_num)
  linarith only [hsqrt]

theorem gauss_moment_8_fifth :
    (∫ s in Ioi (0 : ℝ), s ^ 8 * Real.exp (-(1 / 5 : ℝ) * s ^ 2)) ≤ 9230 := by
  have hd : (0 : ℝ) < 1 / 5 := by norm_num
  have h0 := gauss_moment_0 (d := (1 / 5 : ℝ))
  have h2 := gauss_moment_step hd 0
  have h4 := gauss_moment_step hd 2
  have h6 := gauss_moment_step hd 4
  have h8 := gauss_moment_step hd 6
  have heq : (∫ s in Ioi (0 : ℝ), s ^ 8 * Real.exp (-(1 / 5 : ℝ) * s ^ 2)) =
      (65625 / 32 : ℝ) * Real.sqrt (5 * Real.pi) := by
    rw [h8, h6, h4, h2, h0]
    have hdiv : Real.pi / (1 / 5 : ℝ) = 5 * Real.pi := by ring
    rw [hdiv]; ring
  rw [heq]
  have hpi : 5 * Real.pi ≤ (9 / 2 : ℝ) ^ 2 := by
    have := Real.pi_lt_four
    linarith only [this]
  have hsqrt : Real.sqrt (5 * Real.pi) ≤ 9 / 2 := by
    calc Real.sqrt (5 * Real.pi) ≤ Real.sqrt ((9 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hpi
      _ = 9 / 2 := Real.sqrt_sq (by norm_num)
  linarith only [hsqrt]

/-- Exponential integral on Ioi a: ∫_{a}^{∞} exp(-c s) ds = exp(-c a) / c. -/
lemma integral_exp_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (∫ s in Ioi a, Real.exp (-c * s)) = Real.exp (-c * a) / c := by
  let F : ℝ → ℝ := fun s => -Real.exp (-c * s) / c
  have hderiv : ∀ s, HasDerivAt F (Real.exp (-c * s)) s := by
    intro s
    have h1 : HasDerivAt (fun x => -c * x) (-c * 1) s := (hasDerivAt_id s).const_mul (-c)
    have h2 := ((Real.hasDerivAt_exp (-c * s)).comp s h1).neg.div_const c
    exact h2.congr_deriv (by field_simp [hc.ne'])
  have hint : IntegrableOn (fun s => Real.exp (-c * s)) (Ioi a) := by
    simpa [mul_comm] using integrableOn_exp_mul_Ioi (by linarith : -c < 0) a
  have hzero : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun s => -c * s) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun s => Real.exp (-c * s)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    have hF : F = fun s => (-1 / c) * Real.exp (-c * s) := by funext s; dsimp [F]; ring
    rw [hF]; simpa using h2.const_mul (-1 / c)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hderiv s) hint hzero
  dsimp [F] at hftc
  rw [hftc]; ring

theorem gauss_tail_three_tenths {s0 : ℝ} (hs0 : 40 ≤ s0) :
    (∫ s in Ioi s0, s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2)) ≤ 1 / 1000 := by
  have hint1 : IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2)) (Ioi s0) :=
    (gauss_moment_integrable (by norm_num : (0 : ℝ) < 3 / 10) 2).mono_set
      (Ioi_subset_Ioi (by linarith))
  have hint2 : IntegrableOn (fun s : ℝ => Real.exp (-8 * s)) (Ioi s0) := by
    simpa [mul_comm] using integrableOn_exp_mul_Ioi (by norm_num : (-8 : ℝ) < 0) s0
  have hle : ∀ s ∈ Ioi s0, s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2) ≤ Real.exp (-8 * s) := by
    intro s hs
    have hs40 : 40 ≤ s := by linarith only [hs0, mem_Ioi.mp hs]
    have h1 : s ^ 2 ≤ Real.exp ((1 / 10 : ℝ) * s ^ 2) := by
      have := Real.add_one_le_exp ((1 / 10 : ℝ) * s ^ 2)
      -- 1 + s^2/10 vs s^2? Wait: use (s^2/20)^2 / 2! No, exp(x) >= x^2 / 2 for x >= 0!
      have h2 := Real.sum_le_exp_of_nonneg (x := (1 / 10 : ℝ) * s ^ 2) (by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      have hsq : (40 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs40 2
      nlinarith only [h2, hsq, sq_nonneg s]
    have h2 : Real.exp ((1 / 10 : ℝ) * s ^ 2) * Real.exp (-(3 / 10 : ℝ) * s ^ 2) =
        Real.exp (-(1 / 5 : ℝ) * s ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-(1 / 5 : ℝ) * s ^ 2) ≤ Real.exp (-8 * s) :=
      Real.exp_le_exp.mpr (by nlinarith only [hs40])
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(3 / 10 : ℝ) * s ^ 2)).le
    rw [h2] at h4
    exact h4.trans h3
  have hint_le : (∫ s in Ioi s0, s ^ 2 * Real.exp (-(3 / 10 : ℝ) * s ^ 2)) ≤
      ∫ s in Ioi s0, Real.exp (-8 * s) :=
    setIntegral_mono_on hint1 hint2 measurableSet_Ioi hle
  rw [integral_exp_Ioi (by norm_num : (0 : ℝ) < 8) s0] at hint_le
  have hexp : Real.exp (-8 * s0) ≤ 1 / 1000 := by
    have h1 : Real.exp (-8 * s0) ≤ Real.exp (-320) := Real.exp_le_exp.mpr (by linarith only [hs0])
    have h2 : (1000 : ℝ) ≤ Real.exp 320 := by
      have := Real.sum_le_exp_of_nonneg (x := (320 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith only [this]
    have h3 : Real.exp (-320) ≤ 1 / 1000 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    exact h1.trans h3
  linarith only [hint_le, hexp]

/-- Intermediate-arc normalized integral contribution <= 1/1000 for N >= 100000. -/
theorem mid_arc_integral_bound (m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam) :
    (V m lam) ^ ((3 : ℝ) / 2) *
      (∫ theta in (9 * lam / 32)..(1 / 4 : ℝ),
        2 * (1 - Real.cos theta) * Real.exp (-(m : ℝ) * theta / 180 + 1 / 360)) ≤ 1 / 1000 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    by_contra hle; push Not at hle
    have : (m : ℝ) * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hl.le
    linarith only [hN, this]
  have hab : 9 * lam / 32 ≤ (1 / 4 : ℝ) := by linarith only [hl8]
  -- Pointwise: 2*(1-cos theta) <= theta^2 and theta^2 * exp(-m*theta/180 + 1/360) <= ...
  -- Even simpler: on [a, 1/4], theta^2 <= (1/4)^2 = 1/16, so
  -- 2*(1-cos theta) * exp(-m*theta/180 + 1/360) <= (1/16) * exp(1/360) * exp(-(m/180)*theta)
  --Wait: check if 1/16 * (180/m) * exp(-N/640) * V^(3/2) is tiny!
  -- V^(3/2) <= (2*m/lam)^(3/2) <= (2*m^2/N)^(3/2) = 2^(3/2) * m^3 / N^(3/2),
  -- wait: that has m^2 / exp(N/640) which STILL depends on m if we replace theta^2 by 1/16!
  -- MUST KEEP theta^2 so integral gives 1/c^3 = 180^3/m^3 which cancels m^3/lam^(3/2) -> 1/N^(3/2)!!
  -- Even simpler: theta^2 * exp(-(m/360)*theta) <= (720/m)^2 * exp(-2) <= 720^2 / m^2!
  -- YES!! Split exp(-(m/180)*theta) = exp(-(m/360)*theta) * exp(-(m/360)*theta)!
  -- First factor: ((m/360)*theta)^2 * exp(-(m/360)*theta) <= 2 (since exp(u) >= u^2/2 for u >= 0)!!
  -- So theta^2 * exp(-(m/360)*theta) <= 2 * (360 / m)^2!!
  -- And the remaining integral ∫_{a}^{1/4} exp(-(m/360)*theta) dtheta <= (360 / m) * exp(-(m/360)*a)
  --   = (360 / m) * exp(-N / 1280)!!
  -- Product: 2 * (360 / m)^3 * exp(1/360) * exp(-N / 1280)!!
  -- Multiply by V^(3/2) <= (2*m/lam)^(3/2) = 2^(3/2) * m^3 / N^(3/2):
  -- m^3 CANCELS EXACTLY!! Leaving 2^(5/2) * 360^3 * exp(1/360) / N^(3/2) * exp(-N / 1280)!!
  -- At N = 100000: N / 1280 = 78.125, exp(-78) ~ 10^{-34}, while 2^2.5 * 360^3 / 100000^1.5 = 8.35!!
  -- 8.35 * exp(-78) ~ 10^{-33} << 1/1000!!
  let c := (m : ℝ) / 360
  have hc : 0 < c := by dsimp [c]; positivity
  have hpw : ∀ theta ∈ uIcc (9 * lam / 32) (1 / 4 : ℝ),
      2 * (1 - Real.cos theta) * Real.exp (-(m : ℝ) * theta / 180 + 1 / 360) ≤
        (4 * (360 / (m : ℝ)) ^ 2) * Real.exp (-c * theta) := by
    intro theta hmem
    rw [uIcc_of_le hab] at hmem
    have ht0 : 0 ≤ theta := by linarith only [hl, hmem.1]
    have hcos : 2 * (1 - Real.cos theta) ≤ theta ^ 2 := by
      have := one_sub_cos_le_half_sq theta; linarith only [this]
    have hsplit : Real.exp (-(m : ℝ) * theta / 180 + 1 / 360) =
        Real.exp (1 / 360) * Real.exp (-c * theta) * Real.exp (-c * theta) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c]; ring
    have hexp_c : Real.exp (1 / 360 : ℝ) ≤ 2 := by
      have := (Real.exp_lt_two_add_div_two_sub (x := (1 / 360 : ℝ))
        (by norm_num) (by norm_num)).le
      linarith only [this]
    have hu_sq : (c * theta) ^ 2 * Real.exp (-c * theta) ≤ 2 := by
      have h1 := Real.sum_le_exp_of_nonneg (x := c * theta) (by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      have h2 : (c * theta) ^ 2 / 2 ≤ Real.exp (c * theta) := by
        have : 0 ≤ c * theta := by positivity
        linarith only [h1, this]
      have h3 : (c * theta) ^ 2 * Real.exp (-c * theta) ≤
          2 * Real.exp (c * theta) * Real.exp (-c * theta) :=
        mul_le_mul_of_nonneg_right (show (c * theta) ^ 2 ≤ 2 * Real.exp (c * theta) by linarith only [h2])
          (Real.exp_pos (-c * theta)).le
      have h4 : Real.exp (c * theta) * Real.exp (-c * theta) = 1 := by
        rw [← Real.exp_add]; simp
      linarith only [h3, h4]
    have htheta2 : theta ^ 2 * Real.exp (-c * theta) ≤ 2 * (360 / (m : ℝ)) ^ 2 := by
      have hrew : theta ^ 2 * Real.exp (-c * theta) =
          (360 / (m : ℝ)) ^ 2 * ((c * theta) ^ 2 * Real.exp (-c * theta)) := by
        dsimp [c]; field_simp [hm_pos.ne']
      rw [hrew]
      have := mul_le_mul_of_nonneg_left hu_sq (show 0 ≤ (360 / (m : ℝ)) ^ 2 by positivity)
      linarith only [this]
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right hcos (by positivity :
      0 ≤ Real.exp (1 / 360) * Real.exp (-c * theta) * Real.exp (-c * theta))
    have h2 : theta ^ 2 * (Real.exp (1 / 360) * Real.exp (-c * theta) * Real.exp (-c * theta)) =
        Real.exp (1 / 360) * (theta ^ 2 * Real.exp (-c * theta)) * Real.exp (-c * theta) := by ring
    rw [h2] at h1
    have h3 : Real.exp (1 / 360) * (theta ^ 2 * Real.exp (-c * theta)) ≤
        2 * (2 * (360 / (m : ℝ)) ^ 2) :=
      mul_le_mul hexp_c htheta2 (by positivity) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-c * theta)).le
    linarith only [h1, h4]
  have hint_lhs : IntervalIntegrable (fun theta =>
      2 * (1 - Real.cos theta) * Real.exp (-(m : ℝ) * theta / 180 + 1 / 360))
      volume (9 * lam / 32) (1 / 4) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint_rhs : IntervalIntegrable (fun theta =>
      (4 * (360 / (m : ℝ)) ^ 2) * Real.exp (-c * theta))
      volume (9 * lam / 32) (1 / 4) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint_le := intervalIntegral.integral_mono_on hab hint_lhs hint_rhs
    (fun theta h => hpw theta (by rwa [uIcc_of_le hab]))
  have hrhs_eval : (∫ theta in (9 * lam / 32)..(1 / 4 : ℝ),
        (4 * (360 / (m : ℝ)) ^ 2) * Real.exp (-c * theta)) ≤
      (4 * (360 / (m : ℝ)) ^ 3) * Real.exp (-(m : ℝ) * lam / 1280) := by
    rw [intervalIntegral.integral_const_mul]
    have hftc : (∫ theta in (9 * lam / 32)..(1 / 4 : ℝ), Real.exp (-c * theta)) =
        (Real.exp (-c * (9 * lam / 32)) - Real.exp (-c * (1 / 4))) / c := by
      let F : ℝ → ℝ := fun s => -Real.exp (-c * s) / c
      have hd : ∀ s ∈ uIcc (9 * lam / 32) (1 / 4 : ℝ), HasDerivAt F (Real.exp (-c * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun x => -c * x) (-c * 1) s := (hasDerivAt_id s).const_mul (-c)
        exact (((Real.hasDerivAt_exp (-c * s)).comp s h1).neg.div_const c).congr_deriv
          (by field_simp [hc.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp [F]; ring
    rw [hftc]
    have hsub : (Real.exp (-c * (9 * lam / 32)) - Real.exp (-c * (1 / 4))) / c ≤
        Real.exp (-c * (9 * lam / 32)) / c := by
      apply div_le_div_of_nonneg_right _ hc.le
      linarith [Real.exp_pos (-c * (1 / 4))]
    have hca : -c * (9 * lam / 32) = -(m : ℝ) * lam / 1280 := by dsimp [c]; ring
    rw [hca] at hsub ⊢
    have h1 := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 4 * (360 / (m : ℝ)) ^ 2 by positivity)
    have hrew : 4 * (360 / (m : ℝ)) ^ 2 * (Real.exp (-(m : ℝ) * lam / 1280) / c) =
        4 * (360 / (m : ℝ)) ^ 3 * Real.exp (-(m : ℝ) * lam / 1280) := by
      dsimp [c]; field_simp [hm_pos.ne']
    linarith only [h1, hrew]
  -- Bound V^(3/2) <= (2*m/lam)^(3/2) = 2^(3/2) * m^3 / N^(3/2) <= 3 * m^3 / 100000^(3/2)
  have hV_hi : V m lam ≤ 2 * (m : ℝ) / lam := variance_small_upper m lam hl
  have hV_nn : 0 ≤ V m lam := by
    have := variance_small_lower_eighth m lam hl hl8 (by linarith only [hN])
    exact (by positivity : (0 : ℝ) ≤ (23 / 20 : ℝ) * (m : ℝ) / lam).trans this
  have hV32 : (V m lam) ^ ((3 : ℝ) / 2) ≤ 3 * (m : ℝ) ^ 3 / (100000 : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (V m lam) ^ ((3 : ℝ) / 2) ≤ (2 * (m : ℝ) / lam) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hV_nn hV_hi (by norm_num)
    have h2 : 2 * (m : ℝ) / lam ≤ 2 * (m : ℝ) ^ 2 / 100000 := by
      rw [div_le_div_iff₀ hl (by norm_num)]
      nlinarith only [hN, hm_pos]
    have h3 : (2 * (m : ℝ) / lam) ^ ((3 : ℝ) / 2) ≤ (2 * (m : ℝ) ^ 2 / 100000) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : (2 * (m : ℝ) ^ 2 / 100000) ^ ((3 : ℝ) / 2) =
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ 3 / (100000 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.mul_rpow (by norm_num) (sq_nonneg _),
        show ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (m : ℝ) ^ 3 by
          rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]
          norm_num]
    have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
      nlinarith only [hsq, hnn]
    rw [h4] at h3
    have h5 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h232 (pow_nonneg hm_pos.le 3))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100000) ((3 : ℝ) / 2))
    exact h1.trans (h3.trans h5)
  have h100k : (30000000 : ℝ) ≤ (100000 : ℝ) ^ ((3 : ℝ) / 2) := by
    have hsq : ((100000 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 100000 ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hnn : 0 ≤ (100000 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    nlinarith only [hsq, hnn]
  have hexp_N : Real.exp (-(m : ℝ) * lam / 1280) ≤ 1 / 1000000 := by
    have h1 : Real.exp (-(m : ℝ) * lam / 1280) ≤ Real.exp (-78) :=
      Real.exp_le_exp.mpr (by linarith only [hN])
    have h2 : (1000000 : ℝ) ≤ Real.exp 78 := by
      have h := Real.sum_le_exp_of_nonneg (x := (78 : ℝ)) (by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith only [h]
    have h3 : Real.exp (-78) ≤ 1 / 1000000 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    exact h1.trans h3
  have hprod := mul_le_mul hV32 (hint_le.trans hrhs_eval)
    (intervalIntegral.integral_nonneg hab (fun theta _ => by
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
        (Real.exp_pos _).le))
    (by positivity)
  have hcancel : (3 * (m : ℝ) ^ 3 / (100000 : ℝ) ^ ((3 : ℝ) / 2)) *
      (4 * (360 / (m : ℝ)) ^ 3 * Real.exp (-(m : ℝ) * lam / 1280)) =
      (12 * 360 ^ 3 / (100000 : ℝ) ^ ((3 : ℝ) / 2)) * Real.exp (-(m : ℝ) * lam / 1280) := by
    field_simp [hm_pos.ne']
    ring
  rw [hcancel] at hprod
  have hcoef : 12 * (360 : ℝ) ^ 3 / (100000 : ℝ) ^ ((3 : ℝ) / 2) ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h100k]
  have hfin := mul_le_mul hcoef hexp_N (Real.exp_pos _).le (by norm_num)
  linarith only [hprod, hfin]

/-- High-arc normalized integral contribution <= 1/1000 for N >= 100000, lam <= 1/8. -/
theorem high_arc_integral_bound (m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 100000 ≤ (m : ℝ) * lam) :
    (V m lam) ^ ((3 : ℝ) / 2) *
      (∫ theta in (1 / 4 : ℝ)..Real.pi,
        2 * (1 - Real.cos theta) * (2 * Real.exp (-(m : ℝ) / 200))) ≤ 1 / 1000 := by
  have hm_ge : (800000 : ℝ) ≤ (m : ℝ) := by nlinarith only [hN, hl8]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge]
  have hab : (1 / 4 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hint_le : (∫ theta in (1 / 4 : ℝ)..Real.pi,
      2 * (1 - Real.cos theta) * (2 * Real.exp (-(m : ℝ) / 200))) ≤
      32 * Real.exp (-(m : ℝ) / 200) := by
    have hpw : ∀ theta ∈ uIcc (1 / 4 : ℝ) Real.pi,
        2 * (1 - Real.cos theta) * (2 * Real.exp (-(m : ℝ) / 200)) ≤
          8 * Real.exp (-(m : ℝ) / 200) := by
      intro theta _
      have hc : 1 - Real.cos theta ≤ 2 := by linarith [Real.neg_one_le_cos theta]
      have := mul_le_mul_of_nonneg_right (show 2 * (1 - Real.cos theta) ≤ 4 by linarith only [hc])
        (show 0 ≤ 2 * Real.exp (-(m : ℝ) / 200) by positivity)
      linarith only [this]
    have h1 := intervalIntegral.integral_mono_on hab
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_const (μ := volume)) (fun theta h => hpw theta (by rwa [uIcc_of_le hab]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hpi : Real.pi - 1 / 4 ≤ 4 := by linarith [Real.pi_lt_four]
    have h2 := mul_le_mul_of_nonneg_right hpi (show 0 ≤ 8 * Real.exp (-(m : ℝ) / 200) by positivity)
    linarith only [h1, h2]
  have hV_hi : V m lam ≤ 2 * (m : ℝ) / lam := variance_small_upper m lam hl
  have hV_nn : 0 ≤ V m lam := by
    have := variance_small_lower_eighth m lam hl hl8 (by linarith only [hN])
    exact (by positivity : (0 : ℝ) ≤ (23 / 20 : ℝ) * (m : ℝ) / lam).trans this
  have hV32 : (V m lam) ^ ((3 : ℝ) / 2) ≤ (m : ℝ) ^ 3 := by
    have h1 : (V m lam) ^ ((3 : ℝ) / 2) ≤ (2 * (m : ℝ) / lam) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hV_nn hV_hi (by norm_num)
    have h2 : 2 * (m : ℝ) / lam ≤ (m : ℝ) ^ 2 := by
      rw [div_le_iff₀ hl]; nlinarith only [hN, hm_pos]
    have h3 : (2 * (m : ℝ) / lam) ^ ((3 : ℝ) / 2) ≤ ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (m : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]; norm_num
    exact h1.trans (h3.trans h4.le)
  -- m^3 * 32 * exp(-m/200) <= 1/1000 since exp(m/200) >= (m/200)^4 / 24 = m^4 / 38400000000
  -- Wait: for m >= 800000, m^4 / 384e8 = (m / 384e8) * m^3 is too small; use degree 5:
  -- exp(m/200) >= (m/200)^5 / 120 = m^5 / (32 * 10^10 * 120) = m^5 / (3.84 * 10^13)
  -- At m = 8*10^5: m^2 / (3.84 * 10^13) = 6.4*10^11 / 3.84*10^13 = 1/60 (still < 32000).
  -- Use degree 7: (m/200)^7 / 5040 = (m/200)^4 * (m/200)^3 / 5040 >= 4000^4 / 5040 * (m/200)^3 = 5.08*10^10 * m^3 / 8*10^6 = 6349 * m^3 (almost 32000!)
  -- Use degree 8: (m/200)^8 / 40320 >= 4000^5 / 40320 * (m/200)^3 = 2.54*10^13 * m^3 / 8*10^6 = 3.17*10^6 * m^3 >= 32000 * m^3!!
  have hexp_m : 32000 * (m : ℝ) ^ 3 ≤ Real.exp ((m : ℝ) / 200) := by
    have h := Real.sum_le_exp_of_nonneg (x := (m : ℝ) / 200) (by positivity) 9
    have hterm8 : ((m : ℝ) / 200) ^ 8 / (Nat.factorial 8 : ℝ) ≤
        ∑ i ∈ range 9, ((m : ℝ) / 200) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => ((m : ℝ) / 200) ^ i / (Nat.factorial i : ℝ)) (fun i _ => by positivity) (by simp)
    have h5 : (4000 : ℝ) ^ 5 ≤ ((m : ℝ) / 200) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hm_ge]) 5
    have hpow8 : ((m : ℝ) / 200) ^ 8 = ((m : ℝ) / 200) ^ 5 * ((m : ℝ) / 200) ^ 3 := by ring
    have hmul := mul_le_mul_of_nonneg_right h5 (show 0 ≤ ((m : ℝ) / 200) ^ 3 by positivity)
    have hfact : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hpow8, hfact] at hterm8
    have hnum : 32000 * (m : ℝ) ^ 3 ≤ (4000 : ℝ) ^ 5 * ((m : ℝ) / 200) ^ 3 / 40320 := by
      have : (4000 : ℝ) ^ 5 * ((m : ℝ) / 200) ^ 3 / 40320 =
          ((4000 : ℝ) ^ 5 / (200 ^ 3 * 40320)) * (m : ℝ) ^ 3 := by ring
      rw [this]
      have hc : (32000 : ℝ) ≤ (4000 : ℝ) ^ 5 / (200 ^ 3 * 40320) := by norm_num
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hm_pos.le 3)
    linarith only [h, hterm8, hmul, hnum]
  have hprod := mul_le_mul hV32 hint_le
    (intervalIntegral.integral_nonneg hab (fun theta _ => by
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
        (by positivity)))
    (by positivity)
  have hfin : (m : ℝ) ^ 3 * (32 * Real.exp (-(m : ℝ) / 200)) ≤ 1 / 1000 := by
    rw [show -(m : ℝ) / 200 = -((m : ℝ) / 200) by ring, Real.exp_neg]
    have hpos : 0 < Real.exp ((m : ℝ) / 200) := Real.exp_pos _
    have h1 : (m : ℝ) ^ 3 * (32 * (Real.exp ((m : ℝ) / 200))⁻¹) =
        32 * (m : ℝ) ^ 3 / Real.exp ((m : ℝ) / 200) := by ring
    rw [h1, div_le_div_iff₀ hpos (by norm_num)]
    linarith only [hexp_m]
  exact hprod.trans hfin

#print axioms low_arc_retained_damping
#print axioms mid_arc_phase_bound
#print axioms high_arc_phase_bound
#print axioms gauss_moment_6_fifth
#print axioms gauss_moment_8_fifth
#print axioms gauss_tail_three_tenths
#print axioms mid_arc_integral_bound
#print axioms high_arc_integral_bound

end
end Swarm.BBFM7.OuterFourierDamping
