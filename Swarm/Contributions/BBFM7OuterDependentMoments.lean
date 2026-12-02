import Swarm.Contributions.BBFM7OuterReferenceMoments
import Swarm.Contributions.BBFM7AllTiltDisplacement

/-! Dependent path-law moment bounds on the literal jointExpect measure:
finite-sum L^2 Minkowski inequality, E[varShift] <= 9 / lam^2,
sqrt(E[(lam * meanLoss)^2]) <= (11/2) * log N, elementary log bound
(log N)^2 <= N / 150 for N >= 20000, and the uniform lower bound
gaussianScore3 >= 9/20 for all 0 < lam <= 1/8, N >= 20000, and 0 <= S <= 5. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.OuterDependentMoments

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ReferenceVariance ActualGaussianIntegral OuterReferenceMoments
open AllTiltDisplacement ActualSignedArc128

noncomputable section
set_option maxHeartbeats 2000000

private lemma prob_eq_probability (x : ℝ) : SmallTilt.prob x = probability x := rfl

lemma joint_nonneg_all (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) (hf : ∀ l, 0 ≤ f l) :
    0 ≤ jointExpect d m a b z f := by
  have h := joint_mono_cap d m a b ha z hz (fun _ => 0) f (fun l _ => hf l)
  rw [joint_const d m a b ha z hz 0] at h
  exact h

lemma joint_add (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) :
    jointExpect d m a b z (fun l => f l + g l) =
      jointExpect d m a b z f + jointExpect d m a b z g := by
  have h := joint_linear d m a b ha z hz f g 1 1 0
  simpa only [one_mul, add_zero] using h

lemma joint_sub (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) :
    jointExpect d m a b z (fun l => f l - g l) =
      jointExpect d m a b z f - jointExpect d m a b z g := by
  have h := joint_linear d m a b ha z hz f g 1 (-1) 0
  simpa only [one_mul, neg_one_mul, add_zero, sub_eq_add_neg] using h

lemma joint_finset_sum {ι : Type*} (s : Finset ι) (d m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (f : ι → (ℕ → ℕ) → ℝ) :
    jointExpect d m a b z (fun l => ∑ i ∈ s, f i l) =
      ∑ i ∈ s, jointExpect d m a b z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using joint_const d m a b ha z hz 0
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [joint_add d m a b ha z hz, ih]

/-- Cauchy-Schwarz for the exact conditional jointExpect operator. -/
theorem joint_cauchy_schwarz (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) :
    (jointExpect d m a b z (fun l => f l * g l)) ^ 2 ≤
      jointExpect d m a b z (fun l => (f l) ^ 2) *
        jointExpect d m a b z (fun l => (g l) ^ 2) := by
  let A := jointExpect d m a b z (fun l => (f l) ^ 2)
  let B := jointExpect d m a b z (fun l => f l * g l)
  let C := jointExpect d m a b z (fun l => (g l) ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ jointExpect d m a b z (fun l => (t * f l + g l) ^ 2) :=
      joint_nonneg_all d m a b ha z hz _ (fun l => sq_nonneg _)
    have hexp : (fun l => (t * f l + g l) ^ 2) =
        (fun l => t ^ 2 * (f l) ^ 2 + (2 * t) * (f l * g l) + (g l) ^ 2) := by
      funext l; ring
    rw [hexp, joint_add d m a b ha z hz, joint_add d m a b ha z hz,
      joint_scale d m a b ha z hz, joint_scale d m a b ha z hz] at hnn
    dsimp [A, B, C]
    linarith only [hnn]
  have hA : 0 ≤ A := joint_nonneg_all d m a b ha z hz _ (fun l => sq_nonneg _)
  have hC : 0 ≤ C := joint_nonneg_all d m a b ha z hz _ (fun l => sq_nonneg _)
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h := hquad (-(C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_add] at h
      have h2B : 2 * B ≠ 0 := by positivity
      have heq : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hne]
      rw [heq] at h
      linarith only [h]
    change B ^ 2 ≤ A * C; rw [hA0, hB0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h := hquad (-B / A)
    have hmul := mul_nonneg hApos.le h
    have heq : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']; ring
    rw [heq] at hmul
    linarith only [hmul]

theorem joint_expect_le_sqrt_sq (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    jointExpect d m a b z f ≤
      Real.sqrt (jointExpect d m a b z (fun l => (f l) ^ 2)) := by
  have hcs := joint_cauchy_schwarz d m a b ha z hz f (fun _ => 1)
  have h1 : (fun l => f l * (1 : ℝ)) = f := by funext l; ring
  have h2 : (fun _ : ℕ → ℕ => (1 : ℝ) ^ 2) = fun _ => 1 := by funext l; norm_num
  rw [h1, h2, joint_const d m a b ha z hz 1, mul_one] at hcs
  have hnn : 0 ≤ jointExpect d m a b z (fun l => (f l) ^ 2) :=
    joint_nonneg_all d m a b ha z hz _ (fun l => sq_nonneg _)
  have hsq : (Real.sqrt (jointExpect d m a b z (fun l => (f l) ^ 2))) ^ 2 =
      jointExpect d m a b z (fun l => (f l) ^ 2) := Real.sq_sqrt hnn
  have hs_nn : 0 ≤ Real.sqrt (jointExpect d m a b z (fun l => (f l) ^ 2)) := Real.sqrt_nonneg _
  nlinarith only [hcs, hsq, hs_nn]

/-- L^2 triangle inequality for finite sums under jointExpect. -/
theorem joint_minkowski_finset {ι : Type*} (s : Finset ι) (d m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (f : ι → (ℕ → ℕ) → ℝ) :
    Real.sqrt (jointExpect d m a b z (fun l => (∑ i ∈ s, f i l) ^ 2)) ≤
      ∑ i ∈ s, Real.sqrt (jointExpect d m a b z (fun l => (f i l) ^ 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_pow (by norm_num : 2 ≠ 0)]
    rw [joint_const d m a b ha z hz 0, Real.sqrt_zero]
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    let X := f x
    let Y : (ℕ → ℕ) → ℝ := fun l => ∑ i ∈ s, f i l
    have hsq_eq : (fun l => (X l + Y l) ^ 2) =
        (fun l => (X l) ^ 2 + 2 * (X l * Y l) + (Y l) ^ 2) := by
      funext l; ring
    have hE : jointExpect d m a b z (fun l => (X l + Y l) ^ 2) =
        jointExpect d m a b z (fun l => (X l) ^ 2) +
          2 * jointExpect d m a b z (fun l => X l * Y l) +
          jointExpect d m a b z (fun l => (Y l) ^ 2) := by
      rw [hsq_eq, joint_add d m a b ha z hz, joint_add d m a b ha z hz,
        joint_scale d m a b ha z hz]
    have hcs := joint_cauchy_schwarz d m a b ha z hz X Y
    have hXnn : 0 ≤ jointExpect d m a b z (fun l => (X l) ^ 2) :=
      joint_nonneg_all d m a b ha z hz _ (fun l => sq_nonneg _)
    have hYnn : 0 ≤ jointExpect d m a b z (fun l => (Y l) ^ 2) :=
      joint_nonneg_all d m a b ha z hz _ (fun l => sq_nonneg _)
    have hXY : jointExpect d m a b z (fun l => X l * Y l) ≤
        Real.sqrt (jointExpect d m a b z (fun l => (X l) ^ 2)) *
          Real.sqrt (jointExpect d m a b z (fun l => (Y l) ^ 2)) := by
      have hprod_sq : (Real.sqrt (jointExpect d m a b z (fun l => (X l) ^ 2)) *
          Real.sqrt (jointExpect d m a b z (fun l => (Y l) ^ 2))) ^ 2 =
          jointExpect d m a b z (fun l => (X l) ^ 2) *
            jointExpect d m a b z (fun l => (Y l) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt hXnn, Real.sq_sqrt hYnn]
      have hprod_nn : 0 ≤ Real.sqrt (jointExpect d m a b z (fun l => (X l) ^ 2)) *
          Real.sqrt (jointExpect d m a b z (fun l => (Y l) ^ 2)) := by positivity
      nlinarith only [hcs, hprod_sq, hprod_nn]
    have hle : jointExpect d m a b z (fun l => (X l + Y l) ^ 2) ≤
        (Real.sqrt (jointExpect d m a b z (fun l => (X l) ^ 2)) +
          Real.sqrt (jointExpect d m a b z (fun l => (Y l) ^ 2))) ^ 2 := by
      rw [hE, add_sq, Real.sq_sqrt hXnn, Real.sq_sqrt hYnn]
      linarith only [hXY]
    have hsqrt : Real.sqrt (jointExpect d m a b z (fun l => (X l + Y l) ^ 2)) ≤
        Real.sqrt (jointExpect d m a b z (fun l => (X l) ^ 2)) +
          Real.sqrt (jointExpect d m a b z (fun l => (Y l) ^ 2)) := by
      calc
        Real.sqrt (jointExpect d m a b z (fun l => (X l + Y l) ^ 2))
          ≤ Real.sqrt ((Real.sqrt (jointExpect d m a b z (fun l => (X l) ^ 2)) +
              Real.sqrt (jointExpect d m a b z (fun l => (Y l) ^ 2))) ^ 2) :=
          Real.sqrt_le_sqrt hle
        _ = Real.sqrt (jointExpect d m a b z (fun l => (X l) ^ 2)) +
            Real.sqrt (jointExpect d m a b z (fun l => (Y l) ^ 2)) :=
          Real.sqrt_sq (by positivity)
    exact hsqrt.trans (add_le_add_right ih _)

/-- Pointwise bound 4*v(2t) - 2*v(t) <= 2*p(t) for all t >= 0. -/
private lemma four_v_sub_two_v_le_two_p (t : ℝ) (ht : 0 ≤ t) :
    4 * v (2 * t) - 2 * v t ≤ 2 * p t := by
  let E := Real.exp t
  have hE1 : 1 ≤ E := Real.one_le_exp ht
  have hE2 : Real.exp (2 * t) = E ^ 2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have h1 : 0 < 1 + E := by positivity
  have h2 : 0 < 1 + E ^ 2 := by positivity
  have hden : 0 < (1 + E) ^ 2 * (1 + E ^ 2) ^ 2 := by positivity
  have hnum : 0 ≤ 2 + 4 * E + 2 * E ^ 4 * (2 * E - 1) := by
    have : 0 ≤ 2 * E - 1 := by linarith only [hE1]
    positivity
  have hid : (2 * p t + 2 * v t - 4 * v (2 * t)) * ((1 + E) ^ 2 * (1 + E ^ 2) ^ 2) =
      2 + 4 * E + 2 * E ^ 4 * (2 * E - 1) := by
    unfold v p
    rw [hE2]
    change (2 * (1 / (1 + E)) + 2 * (1 / (1 + E) * (1 - 1 / (1 + E))) -
        4 * (1 / (1 + E ^ 2) * (1 - 1 / (1 + E ^ 2)))) *
      ((1 + E) ^ 2 * (1 + E ^ 2) ^ 2) = _
    field_simp [h1.ne', h2.ne']
    ring
  have hnn : 0 ≤ (2 * p t + 2 * v t - 4 * v (2 * t)) * ((1 + E) ^ 2 * (1 + E ^ 2) ^ 2) := by
    rw [hid]; exact hnum
  have hres := nonneg_of_mul_nonneg_left hnn hden
  linarith only [hres]

/-- For t >= 3/2, 4*v(2t) <= 2*v(t), so coarse-level variance shifts are nonpositive. -/
private lemma four_v_le_two_v_of_ge_three_halves (t : ℝ) (ht : 3 / 2 ≤ t) :
    4 * v (2 * t) ≤ 2 * v t := by
  let E := Real.exp t
  have hE3 : (3 : ℝ) ≤ E := by
    have h1 := Real.add_one_le_exp (t / 2)
    have h2 : (7 / 4 : ℝ) ≤ Real.exp (t / 2) := by linarith only [h1, ht]
    have hsq : E = (Real.exp (t / 2)) ^ 2 := by
      dsimp [E]; rw [pow_two, ← Real.exp_add]; congr 1; ring
    have h3 : (7 / 4 : ℝ) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    linarith only [hsq, h3]
  have hE2 : Real.exp (2 * t) = E ^ 2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have h1 : 0 < 1 + E := by positivity
  have h2 : 0 < 1 + E ^ 2 := by positivity
  have hden : 0 < (1 + E) ^ 2 * (1 + E ^ 2) ^ 2 := by positivity
  have hpoly : 0 ≤ E ^ 4 - 2 * E ^ 3 - 2 * E ^ 2 - 2 * E + 1 := by
    have hfac : E ^ 4 - 2 * E ^ 3 - 2 * E ^ 2 - 2 * E + 1 =
        (E - 3) * (E ^ 3 + E ^ 2 + E + 1) + 4 := by ring
    rw [hfac]
    have : 0 ≤ E - 3 := by linarith only [hE3]
    positivity
  have hid : (2 * v t - 4 * v (2 * t)) * ((1 + E) ^ 2 * (1 + E ^ 2) ^ 2) =
      2 * E * (E ^ 4 - 2 * E ^ 3 - 2 * E ^ 2 - 2 * E + 1) := by
    unfold v p
    rw [hE2]
    change (2 * (1 / (1 + E) * (1 - 1 / (1 + E))) -
        4 * (1 / (1 + E ^ 2) * (1 - 1 / (1 + E ^ 2)))) *
      ((1 + E) ^ 2 * (1 + E ^ 2) ^ 2) = _
    field_simp [h1.ne', h2.ne']
    ring
  have hnn : 0 ≤ (2 * v t - 4 * v (2 * t)) * ((1 + E) ^ 2 * (1 + E ^ 2) ^ 2) := by
    rw [hid]
    exact mul_nonneg (by positivity) hpoly
  have hres := nonneg_of_mul_nonneg_left hnn hden
  linarith only [hres]

/-- For any 0 < lam and d, E[varShift] <= 9 / lam^2 under the exact joint law. -/
theorem joint_varShift_le (d m : ℕ) (lam : ℝ) (hl : 0 < lam) :
    jointExpect d m m 0 (Real.exp (-lam)) (varShift d (Real.exp (-lam))) ≤
      9 / lam ^ 2 := by
  let z := Real.exp (-lam)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hterm : ∀ i ∈ range d,
      jointExpect d m m 0 z (fun l =>
        ((2 : ℝ) ^ i) ^ 2 *
          (4 * variance (probability ((levelTilt i z) ^ 2)) -
            2 * variance (probability (levelTilt i z))) * (l i : ℝ)) ≤
      if lam * (2 : ℝ) ^ i < 3 / 2 then 3 * (4 : ℝ) ^ i else 0 := by
    intro i hi
    have hti : levelTilt i z = Real.exp (-(lam * (2 : ℝ) ^ i)) := by
      dsimp [z]
      rw [levelTilt_exp_neg]
      unfold D stride; push_cast; rfl
    have hti2 : (levelTilt i z) ^ 2 = Real.exp (-(2 * (lam * (2 : ℝ) ^ i))) := by
      rw [hti, pow_two, ← Real.exp_add]; congr 1; ring
    rw [hti2, hti, variance_probability_exp_neg, variance_probability_exp_neg]
    split_ifs with hlt
    · have hcoef := four_v_sub_two_v_le_two_p (lam * (2 : ℝ) ^ i) (by positivity)
      have hp_eq : p (lam * (2 : ℝ) ^ i) = SmallTilt.prob (levelTilt i z) := by
        rw [hti, prob_eq_probability, probability_exp_neg]
      have hpw : ∀ (l : ℕ → ℕ),
          ((2 : ℝ) ^ i) ^ 2 * (4 * v (2 * (lam * (2 : ℝ) ^ i)) - 2 * v (lam * (2 : ℝ) ^ i)) *
            (l i : ℝ) ≤
          2 * ((2 : ℝ) ^ i) ^ 2 * (SmallTilt.prob (levelTilt i z) * (l i : ℝ)) := by
        intro l
        rw [← hp_eq]
        have h1 := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (l i))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((2 : ℝ) ^ i) ^ 2 by positivity)
        linarith only [h2]
      have hmono := joint_mono_cap d m m 0 le_rfl z hz.le _ _ (fun l _ => hpw l)
      have hrhs : jointExpect d m m 0 z
          (fun l => 2 * ((2 : ℝ) ^ i) ^ 2 * (SmallTilt.prob (levelTilt i z) * (l i : ℝ))) =
          2 * ((2 : ℝ) ^ i) ^ 2 *
            pathExpect i m m 0 z (fun n => SmallTilt.prob (levelTilt i z) * (n : ℝ)) := by
        rw [joint_scale d m m 0 le_rfl z hz.le,
          joint_marginal d i m m 0 (mem_range.mp hi) le_rfl z hz.le
            (fun n => SmallTilt.prob (levelTilt i z) * (n : ℝ))]
      rw [hrhs] at hmono
      have hmom := (actual_scaled_lag_moments i m 0 z hz hz1).1
      have h4i : ((2 : ℝ) ^ i) ^ 2 = (4 : ℝ) ^ i := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4i] at hmono ⊢
      have hstep := mul_le_mul_of_nonneg_left hmom (show 0 ≤ 2 * (4 : ℝ) ^ i by positivity)
      linarith only [hmono, hstep]
    · push Not at hlt
      have hcoef := four_v_le_two_v_of_ge_three_halves (lam * (2 : ℝ) ^ i) hlt
      have hpw : ∀ (l : ℕ → ℕ),
          ((2 : ℝ) ^ i) ^ 2 * (4 * v (2 * (lam * (2 : ℝ) ^ i)) - 2 * v (lam * (2 : ℝ) ^ i)) *
            (l i : ℝ) ≤ 0 := by
        intro l
        have h1 : 4 * v (2 * (lam * (2 : ℝ) ^ i)) - 2 * v (lam * (2 : ℝ) ^ i) ≤ 0 := by
          linarith only [hcoef]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1) (Nat.cast_nonneg _)
      have hmono := joint_mono_cap d m m 0 le_rfl z hz.le _ (fun _ => 0) (fun l _ => hpw l)
      rw [joint_const d m m 0 le_rfl z hz.le 0] at hmono
      exact hmono
  have hsum_eq : jointExpect d m m 0 z (varShift d z) =
      ∑ i ∈ range d, jointExpect d m m 0 z (fun l =>
        ((2 : ℝ) ^ i) ^ 2 *
          (4 * variance (probability ((levelTilt i z) ^ 2)) -
            2 * variance (probability (levelTilt i z))) * (l i : ℝ)) := by
    unfold varShift
    exact joint_finset_sum (range d) d m m 0 le_rfl z hz.le _
  rw [hsum_eq]
  have h1 := Finset.sum_le_sum hterm
  -- Bound ∑_{i < d, lam * 2^i < 3/2} 3 * 4^i <= 9 / lam^2
  have hgeo : ∀ n : ℕ, (∑ i ∈ range n, if lam * (2 : ℝ) ^ i < 3 / 2 then 3 * (4 : ℝ) ^ i else 0) ≤
      9 / lam ^ 2 := by
    intro n
    by_cases hex : ∃ i < n, lam * (2 : ℝ) ^ i < 3 / 2
    · -- Let k be the largest i < n with lam * 2^i < 3/2
      let s := (range n).filter (fun i => lam * (2 : ℝ) ^ i < 3 / 2)
      have hs_ne : s.Nonempty := by
        obtain ⟨i, hi, hlt⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨mem_range.mpr hi, hlt⟩⟩
      let k := s.max' hs_ne
      have hk_mem : k ∈ s := Finset.max'_mem s hs_ne
      have hk_lt : lam * (2 : ℝ) ^ k < 3 / 2 := (Finset.mem_filter.mp hk_mem).2
      have hsub : ∑ i ∈ range n, (if lam * (2 : ℝ) ^ i < 3 / 2 then 3 * (4 : ℝ) ^ i else 0) =
          ∑ i ∈ s, 3 * (4 : ℝ) ^ i := by
        rw [Finset.sum_filter]
      rw [hsub]
      have hs_sub : s ⊆ range (k + 1) := by
        intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s i hi))
      have hle1 : ∑ i ∈ s, 3 * (4 : ℝ) ^ i ≤ ∑ i ∈ range (k + 1), 3 * (4 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ => by positivity)
      have h4sum : ∑ i ∈ range (k + 1), 3 * (4 : ℝ) ^ i = (4 : ℝ) ^ (k + 1) - 1 := by
        induction k with
        | zero => simp; norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
      rw [h4sum] at hle1
      have h4k : (4 : ℝ) ^ (k + 1) = 4 * ((2 : ℝ) ^ k) ^ 2 := by
        rw [pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]; ring
      have h2k : (2 : ℝ) ^ k < (3 / 2 : ℝ) / lam := (lt_div_iff₀ hl).mpr (by linarith only [hk_lt])
      have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ((3 / 2 : ℝ) / lam) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2k.le 2
      have hbound : 4 * ((2 : ℝ) ^ k) ^ 2 ≤ 9 / lam ^ 2 := by
        have h9 : 4 * ((3 / 2 : ℝ) / lam) ^ 2 = 9 / lam ^ 2 := by
          field_simp [hl.ne']; ring
        linarith only [hsq, h9]
      linarith only [hle1, h4k, hbound]
    · push Not at hex
      have h0 : ∑ i ∈ range n, (if lam * (2 : ℝ) ^ i < 3 / 2 then 3 * (4 : ℝ) ^ i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [not_lt.mpr (hex i (mem_range.mp hi))]
      rw [h0]; positivity
  exact h1.trans (hgeo d)

/-- Elementary log bounds for N >= 20000: 9.8 <= log N and (log N)^2 <= N / 150. -/
theorem log_bounds_20000 {N : ℝ} (hN : 20000 ≤ N) :
    (49 / 5 : ℝ) ≤ Real.log N ∧ (Real.log N) ^ 2 ≤ N / 150 := by
  have hNpos : 0 < N := by linarith only [hN]
  have hexp_q_hi : Real.exp (1 / 4 : ℝ) ≤ 9 / 7 := by
    have h := (Real.exp_lt_two_add_div_two_sub (x := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)).le
    linarith only [h]
  have hexp9_hi : Real.exp 9 ≤ (9 / 7 : ℝ) ^ 36 := by
    have hpow : Real.exp 9 = (Real.exp (1 / 4 : ℝ)) ^ 36 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_q_hi 36
  have hexp08_hi : Real.exp (4 / 5 : ℝ) ≤ 7 / 3 := by
    have h := (Real.exp_lt_two_add_div_two_sub (x := (4 / 5 : ℝ))
      (by norm_num) (by norm_num)).le
    linarith only [h]
  have hexp98_hi : Real.exp (49 / 5 : ℝ) ≤ 20000 := by
    have hsplit : Real.exp (49 / 5 : ℝ) = Real.exp 9 * Real.exp (4 / 5 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have h1 := mul_le_mul hexp9_hi hexp08_hi (Real.exp_pos _).le (by positivity)
    have hnum : (9 / 7 : ℝ) ^ 36 * (7 / 3 : ℝ) ≤ 20000 := by norm_num
    linarith only [h1, hnum]
  have hlog_ge : (49 / 5 : ℝ) ≤ Real.log N := by
    rw [← Real.log_exp (49 / 5 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (hexp98_hi.trans hN)
  have hexp1_lo : (271 / 100 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 6
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hexp9_lo : (271 / 100 : ℝ) ^ 9 ≤ Real.exp 9 := by
    have hpow : Real.exp 9 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    exact pow_le_pow_left₀ (by norm_num) hexp1_lo 9
  have hexp08_lo : (11 / 5 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (4 / 5 : ℝ)) (by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hexp98_lo : (17000 : ℝ) ≤ Real.exp (49 / 5 : ℝ) := by
    have hsplit : Real.exp (49 / 5 : ℝ) = Real.exp 9 * Real.exp (4 / 5 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have h1 := mul_le_mul hexp9_lo hexp08_lo (by norm_num) (Real.exp_pos _).le
    have hnum : (17000 : ℝ) ≤ (271 / 100 : ℝ) ^ 9 * (11 / 5 : ℝ) := by norm_num
    linarith only [h1, hnum]
  let u := Real.log N - 49 / 5
  have hu : 0 ≤ u := by dsimp [u]; linarith only [hlog_ge]
  have hexpu : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hN_eq : N = Real.exp (49 / 5 : ℝ) * Real.exp u := by
    rw [← Real.exp_add]
    have : (49 / 5 : ℝ) + u = Real.log N := by dsimp [u]; ring
    rw [this, Real.exp_log hNpos]
  have hN_ge : 17000 * (1 + u + u ^ 2 / 2) ≤ N := by
    rw [hN_eq]
    exact mul_le_mul hexp98_lo hexpu (by positivity) (Real.exp_pos _).le
  have hlog_eq : Real.log N = 49 / 5 + u := by dsimp [u]; ring
  have hsq : 150 * (Real.log N) ^ 2 ≤ N := by
    rw [hlog_eq]
    nlinarith only [hN_ge, hu, sq_nonneg u]
  exact ⟨hlog_ge, by linarith only [hsq]⟩

/-- L^2 bound on lam * meanLoss under the exact joint law for all 0 < lam <= 1/8
and N = m * lam >= 20000. -/
theorem joint_meanLoss_L2_le (d m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hN : 20000 ≤ (m : ℝ) * lam) :
    Real.sqrt (jointExpect d m m 0 (Real.exp (-lam))
      (fun l => (lam * meanLoss d (Real.exp (-lam)) l) ^ 2)) ≤
      (11 / 2 : ℝ) * Real.log ((m : ℝ) * lam) := by
  let z := Real.exp (-lam)
  let N := (m : ℝ) * lam
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlog := log_bounds_20000 hN
  have hlog_pos : 0 < Real.log N := by linarith only [hlog.1]
  -- Pointwise domination: 0 <= meanLoss <= ∑ 2 * 2^i * (prob(levelTilt i z) * l i)
  let g : ℕ → (ℕ → ℕ) → ℝ := fun i l =>
    2 * (2 : ℝ) ^ i * (SmallTilt.prob (levelTilt i z) * (l i : ℝ))
  have hml_le : ∀ l, (meanLoss d z l) ^ 2 ≤ (∑ i ∈ range d, g i l) ^ 2 := by
    intro l
    have h0 : 0 ≤ meanLoss d z l := meanLoss_nonneg d z hz hz1 l
    have hle : meanLoss d z l ≤ ∑ i ∈ range d, g i l := by
      unfold meanLoss
      apply Finset.sum_le_sum
      intro i _
      dsimp [g]
      have hp2_nn : 0 ≤ probability ((levelTilt i z) ^ 2) := by
        unfold probability
        have hlt := levelTilt_range i z hz hz1
        exact div_nonneg (sq_nonneg _) (by positivity)
      rw [prob_eq_probability]
      have hdiff : probability (levelTilt i z) - probability ((levelTilt i z) ^ 2) ≤
          probability (levelTilt i z) := by linarith only [hp2_nn]
      have h1 := mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg (l i))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (2 : ℝ) ^ i by positivity)
      linarith only [h2]
    exact pow_le_pow_left₀ h0 hle 2
  have hE_le : jointExpect d m m 0 z (fun l => (lam * meanLoss d z l) ^ 2) ≤
      lam ^ 2 * jointExpect d m m 0 z (fun l => (∑ i ∈ range d, g i l) ^ 2) := by
    have h1 : (fun l => (lam * meanLoss d z l) ^ 2) = (fun l => lam ^ 2 * (meanLoss d z l) ^ 2) := by
      funext l; ring
    rw [h1, joint_scale d m m 0 le_rfl z hz.le]
    exact mul_le_mul_of_nonneg_left
      (joint_mono_cap d m m 0 le_rfl z hz.le _ _ (fun l _ => hml_le l)) (sq_nonneg lam)
  have hsqrt_le : Real.sqrt (jointExpect d m m 0 z (fun l => (lam * meanLoss d z l) ^ 2)) ≤
      lam * Real.sqrt (jointExpect d m m 0 z (fun l => (∑ i ∈ range d, g i l) ^ 2)) := by
    calc
      Real.sqrt (jointExpect d m m 0 z (fun l => (lam * meanLoss d z l) ^ 2))
        ≤ Real.sqrt (lam ^ 2 * jointExpect d m m 0 z (fun l => (∑ i ∈ range d, g i l) ^ 2)) :=
        Real.sqrt_le_sqrt hE_le
      _ = lam * Real.sqrt (jointExpect d m m 0 z (fun l => (∑ i ∈ range d, g i l) ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hl.le]
  have hmink := joint_minkowski_finset (range d) d m m 0 le_rfl z hz.le g
  -- Rewrite each marginal L^2 norm via joint_marginal
  have hmarg : ∀ i ∈ range d,
      Real.sqrt (jointExpect d m m 0 z (fun l => (g i l) ^ 2)) =
        2 * (2 : ℝ) ^ i * Real.sqrt (pathExpect i m m 0 z
          (fun l => (SmallTilt.prob (levelTilt i z) * (l : ℝ)) ^ 2)) := by
    intro i hi
    have hsq : (fun l => (g i l) ^ 2) =
        (fun l => (2 * (2 : ℝ) ^ i) ^ 2 *
          (SmallTilt.prob (levelTilt i z) * (l i : ℝ)) ^ 2) := by
      funext l; dsimp [g]; ring
    rw [hsq, joint_scale d m m 0 le_rfl z hz.le,
      joint_marginal d i m m 0 (mem_range.mp hi) le_rfl z hz.le
        (fun n => (SmallTilt.prob (levelTilt i z) * (n : ℝ)) ^ 2),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsum_marg : ∑ i ∈ range d, Real.sqrt (jointExpect d m m 0 z (fun l => (g i l) ^ 2)) =
      ∑ i ∈ range d, 2 * (2 : ℝ) ^ i * Real.sqrt (pathExpect i m m 0 z
        (fun l => (SmallTilt.prob (levelTilt i z) * (l : ℝ)) ^ 2)) :=
    Finset.sum_congr rfl hmarg
  -- Choose cutoff d0: smallest k such that lam * 2^k >= log N
  have hex_cut : ∃ k : ℕ, Real.log N ≤ lam * (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log N / lam)
    refine ⟨k, ?_⟩
    have h2k_all : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast; rw [pow_succ]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith only [ih, h1]
    have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := h2k_all k
    have h1 : Real.log N / lam < (2 : ℝ) ^ k := lt_of_lt_of_le hk h2k
    have h2 := (div_lt_iff₀ hl).mp h1
    linarith only [h2]
  classical
  let d0 := Nat.find hex_cut
  have hd0_ge : Real.log N ≤ lam * (2 : ℝ) ^ d0 := Nat.find_spec hex_cut
  have hpow_d0 : ∑ i ∈ range d0, (2 : ℝ) ^ i ≤ 2 * Real.log N / lam := by
    have hgeo : ∑ i ∈ range d0, (2 : ℝ) ^ i = (2 : ℝ) ^ d0 - 1 := by
      induction d0 with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hgeo]
    cases hd0_eq : d0 with
    | zero =>
      simp only [pow_zero, sub_self]
      positivity
    | succ k =>
      have hk_lt : lam * (2 : ℝ) ^ k < Real.log N := by
        have hmin := Nat.find_min hex_cut (show k < d0 by omega)
        push Not at hmin
        exact hmin
      have h2d0 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      rw [h2d0]
      have hdiv : (2 : ℝ) ^ k < Real.log N / lam := (lt_div_iff₀ hl).mpr (by linarith only [hk_lt])
      have hmul2 : 2 * (Real.log N / lam) = 2 * Real.log N / lam := by ring
      linarith only [hdiv, hmul2]
  have hbudget : ∑ i ∈ range d, 2 * (2 : ℝ) ^ i * Real.sqrt (pathExpect i m m 0 z
        (fun l => (SmallTilt.prob (levelTilt i z) * (l : ℝ)) ^ 2)) ≤
      ((7 / 2 : ℝ) * Real.log N + 69 / 4) / lam := by
    by_cases hdd : d ≤ d0
    · have hsub : ∑ i ∈ range d, 2 * (2 : ℝ) ^ i * Real.sqrt (pathExpect i m m 0 z
            (fun l => (SmallTilt.prob (levelTilt i z) * (l : ℝ)) ^ 2)) ≤
          ∑ i ∈ range d0, 2 * (2 : ℝ) ^ i * Real.sqrt (pathExpect i m m 0 z
            (fun l => (SmallTilt.prob (levelTilt i z) * (l : ℝ)) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdd) (fun _ _ _ => by positivity)
      have hlow := actual_low_mean_budget d0 m 0 lam hl
      have hmul := mul_le_mul_of_nonneg_left hpow_d0 (by norm_num : (0 : ℝ) ≤ 7 / 4)
      have h4 : (0 : ℝ) ≤ 4 / lam := by positivity
      have hcalc : (7 / 4 : ℝ) * (2 * Real.log N / lam) + 53 / 4 / lam ≤
          ((7 / 2 : ℝ) * Real.log N + 69 / 4) / lam := by
        have : (7 / 4 : ℝ) * (2 * Real.log N / lam) + 53 / 4 / lam + 4 / lam =
            ((7 / 2 : ℝ) * Real.log N + 69 / 4) / lam := by
          field_simp [hl.ne']; ring
        linarith only [this, h4]
      exact hsub.trans (hlow.trans (by linarith only [hmul, hcalc]))
    · push Not at hdd
      let h := d - d0
      have hd_eq : d = d0 + h := by omega
      rw [hd_eq, Finset.sum_range_add]
      have hlow := actual_low_mean_budget d0 m 0 lam hl
      have hmul := mul_le_mul_of_nonneg_left hpow_d0 (by norm_num : (0 : ℝ) ≤ 7 / 4)
      have hcut_exp : Real.exp (-lam * (2 : ℝ) ^ d0) ≤ 1 / N := by
        have h1 : Real.exp (-lam * (2 : ℝ) ^ d0) ≤ Real.exp (-Real.log N) :=
          Real.exp_le_exp.mpr (by linarith only [hd0_ge])
        have hNpos : 0 < N := by linarith only [hN]
        rw [Real.exp_neg, Real.exp_log hNpos, ← one_div] at h1
        exact h1
      have hcut_quarter : Real.exp (-lam * (2 : ℝ) ^ d0) ≤ 1 / 4 := by
        have h1 : 1 / N ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hN])
        exact hcut_exp.trans h1
      have hhigh := actual_high_mean_budget d0 h m 0 lam hl hcut_quarter
      have hhigh_le : 4 * (m : ℝ) * Real.exp (-lam * (2 : ℝ) ^ d0) ≤ 4 / lam := by
        have h1 := mul_le_mul_of_nonneg_left hcut_exp (show 0 ≤ 4 * (m : ℝ) by positivity)
        have h2 : 4 * (m : ℝ) * (1 / N) = 4 / lam := by
          dsimp [N]
          have hmpos : (0 : ℝ) < (m : ℝ) := by
            by_contra hle; push Not at hle
            have : (m : ℝ) * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hl.le
            linarith only [hN, this]
          field_simp [hl.ne', hmpos.ne']
        linarith only [h1, h2]
      have hcalc : (7 / 4 : ℝ) * (2 * Real.log N / lam) + 53 / 4 / lam + 4 / lam =
          ((7 / 2 : ℝ) * Real.log N + 69 / 4) / lam := by
        field_simp [hl.ne']; ring
      linarith only [hlow, hmul, hhigh, hhigh_le, hcalc]
  have hcombined : Real.sqrt (jointExpect d m m 0 z (fun l => (lam * meanLoss d z l) ^ 2)) ≤
      (7 / 2 : ℝ) * Real.log N + 69 / 4 := by
    have h1 : Real.sqrt (jointExpect d m m 0 z (fun l => (∑ i ∈ range d, g i l) ^ 2)) ≤ ((7 / 2 : ℝ) * Real.log N + 69 / 4) / lam := by
      exact hmink.trans (by rw [hsum_marg]; exact hbudget)
    have h2 := mul_le_mul_of_nonneg_left h1 hl.le
    have h3 : lam * (((7 / 2 : ℝ) * Real.log N + 69 / 4) / lam) =
        (7 / 2 : ℝ) * Real.log N + 69 / 4 := by field_simp [hl.ne']
    linarith only [hsqrt_le, h2, h3]
  linarith only [hcombined, hlog.1]

/-- First-moment bound on the adverse excess max 0 (lam * meanLoss - S). -/
theorem joint_meanLoss_excess_le (d m : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hN : 20000 ≤ (m : ℝ) * lam) (hS : 0 ≤ S) :
    jointExpect d m m 0 (Real.exp (-lam))
      (fun l => max 0 (lam * meanLoss d (Real.exp (-lam)) l - S)) ≤
      (11 / 2 : ℝ) * Real.log ((m : ℝ) * lam) := by
  let z := Real.exp (-lam)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpw : ∀ l, max 0 (lam * meanLoss d z l - S) ≤ lam * meanLoss d z l := by
    intro l
    have h0 : 0 ≤ lam * meanLoss d z l := mul_nonneg hl.le (meanLoss_nonneg d z hz hz1 l)
    exact max_le h0 (by linarith only [hS])
  have h1 := joint_mono_cap d m m 0 le_rfl z hz.le _ _ (fun l _ => hpw l)
  have h2 := joint_expect_le_sqrt_sq d m m 0 le_rfl z hz.le (fun l => lam * meanLoss d z l)
  have h3 := joint_meanLoss_L2_le d m lam hl hN
  exact h1.trans (h2.trans h3)

/-- Uniform positive lower bound gaussianScore3 >= 9/20 for all 0 < lam <= 1/8,
N = m*lam >= 20000, and any saddle shift 0 <= S <= 5 (covering both S=4 and S=5). -/
theorem gaussianScore3_lower_unbounded (m k : ℕ) (lam S : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1 / 8) (hN : 20000 ≤ (m : ℝ) * lam)
    (hS0 : 0 ≤ S) (hS5 : S ≤ 5)
    (hk : (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - S / lam) :
    (9 / 20 : ℝ) ≤ gaussianScore3 (Nat.log 2 m + 1) m (Real.exp (-lam)) (V m lam) k := by
  let d := Nat.log 2 m + 1
  let z := Real.exp (-lam)
  let N := (m : ℝ) * lam
  let V0 := V m lam
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hV_lo : (23 / 20 : ℝ) * (m : ℝ) / lam ≤ V0 :=
    variance_small_lower_eighth m lam hl hl8 (by linarith only [hN])
  have hV_pos : 0 < V0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      by_contra hle; push Not at hle
      have : (m : ℝ) * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hl.le
      linarith only [hN, this]
    have : 0 < (23 / 20 : ℝ) * (m : ℝ) / lam := by positivity
    linarith only [hV_lo, this]
  have hlam2V : (23 / 20 : ℝ) * N ≤ lam ^ 2 * V0 := by
    have h1 := (div_le_iff₀ hl).mp hV_lo
    dsimp [N]
    nlinarith only [h1, hl]
  -- Pointwise lower bound inside gaussianScore3
  have hscore_pw : ∀ l,
      1 - (3 / 2 : ℝ) * (varShift d z l / V0) -
        3 * ((S ^ 2 + (lam * meanLoss d z l) ^ 2) / (lam ^ 2 * V0)) ≤
      1 - (3 / 2 : ℝ) * (varShift d z l / V0) -
        3 * ((refMean d m z - (k : ℝ) - meanLoss d z l) / Real.sqrt V0) ^ 2 := by
    intro l
    have hdiff : refMean d m z - (k : ℝ) - meanLoss d z l =
        (S - lam * meanLoss d z l) / lam := by
      rw [hk]; field_simp [hl.ne']; ring
    rw [hdiff, div_pow, div_pow, Real.sq_sqrt hV_pos.le, div_div]
    have hml_nn : 0 ≤ lam * meanLoss d z l := mul_nonneg hl.le (meanLoss_nonneg d z hz hz1 l)
    have hsq : (S - lam * meanLoss d z l) ^ 2 ≤ S ^ 2 + (lam * meanLoss d z l) ^ 2 := by
      nlinarith only [mul_nonneg hS0 hml_nn]
    have hdiv := div_le_div_of_nonneg_right hsq (show 0 ≤ lam ^ 2 * V0 by positivity)
    linarith only [hdiv]
  have hmono := joint_mono_cap d m m 0 le_rfl z hz.le _ _ (fun l _ => hscore_pw l)
  -- Expand LHS by linearity of jointExpect
  have hlhs_eq :
      jointExpect d m m 0 z (fun l =>
        1 - (3 / 2 : ℝ) * (varShift d z l / V0) -
          3 * ((S ^ 2 + (lam * meanLoss d z l) ^ 2) / (lam ^ 2 * V0))) =
      1 - (3 / (2 * V0)) * jointExpect d m m 0 z (varShift d z) -
        (3 / (lam ^ 2 * V0)) *
          (S ^ 2 + jointExpect d m m 0 z (fun l => (lam * meanLoss d z l) ^ 2)) := by
    have hrew : (fun l =>
        1 - (3 / 2 : ℝ) * (varShift d z l / V0) -
          3 * ((S ^ 2 + (lam * meanLoss d z l) ^ 2) / (lam ^ 2 * V0))) =
        (fun l => (1 - 3 * S ^ 2 / (lam ^ 2 * V0)) -
          ((3 / (2 * V0)) * varShift d z l +
            (3 / (lam ^ 2 * V0)) * (lam * meanLoss d z l) ^ 2)) := by
      funext l; ring
    rw [hrew, joint_sub d m m 0 le_rfl z hz.le, joint_const d m m 0 le_rfl z hz.le,
      joint_add d m m 0 le_rfl z hz.le, joint_scale d m m 0 le_rfl z hz.le,
      joint_scale d m m 0 le_rfl z hz.le]
    ring
  rw [hlhs_eq] at hmono
  -- Plug in E[varShift] <= 9 / lam^2 and E[(lam * meanLoss)^2] <= (121/4) * (log N)^2 <= (121/600) * N
  have hvs := joint_varShift_le d m lam hl
  have hvs_term : (3 / (2 * V0)) * jointExpect d m m 0 z (varShift d z) ≤ 12 / 20000 := by
    have h1 := mul_le_mul_of_nonneg_left hvs (show 0 ≤ 3 / (2 * V0) by positivity)
    have h2 : (3 / (2 * V0)) * (9 / lam ^ 2) = 27 / (2 * (lam ^ 2 * V0)) := by
      field_simp [hV_pos.ne', hl.ne']; ring
    have h3 : 27 / (2 * (lam ^ 2 * V0)) ≤ 27 / (2 * ((23 / 20 : ℝ) * N)) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hN]) (by linarith only [hlam2V])
    have h4 : 27 / (2 * ((23 / 20 : ℝ) * N)) ≤ 12 / 20000 := by
      rw [div_le_div_iff₀ (by linarith only [hN]) (by norm_num)]
      linarith only [hN]
    linarith only [h1, h2, h3, h4]
  have hL2 := joint_meanLoss_L2_le d m lam hl hN
  have hlog := log_bounds_20000 hN
  have hE2 : jointExpect d m m 0 z (fun l => (lam * meanLoss d z l) ^ 2) ≤ (121 / 600 : ℝ) * N := by
    have hnn := joint_nonneg_all d m m 0 le_rfl z hz.le (fun l => (lam * meanLoss d z l) ^ 2)
      (fun _ => sq_nonneg _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL2 2
    rw [Real.sq_sqrt hnn] at hsq
    have hstep : ((11 / 2 : ℝ) * Real.log N) ^ 2 = (121 / 4 : ℝ) * (Real.log N) ^ 2 := by ring
    rw [hstep] at hsq
    have hlog2 := mul_le_mul_of_nonneg_left hlog.2 (by norm_num : (0 : ℝ) ≤ 121 / 4)
    linarith only [hsq, hlog2]
  have hS2 : S ^ 2 ≤ (1 / 800 : ℝ) * N := by
    have h1 : S ^ 2 ≤ 25 := by nlinarith only [hS0, hS5]
    linarith only [h1, hN]
  have hmean_term : (3 / (lam ^ 2 * V0)) *
      (S ^ 2 + jointExpect d m m 0 z (fun l => (lam * meanLoss d z l) ^ 2)) ≤ 487 / 920 := by
    have hnum : S ^ 2 + jointExpect d m m 0 z (fun l => (lam * meanLoss d z l) ^ 2) ≤
        (487 / 2400 : ℝ) * N := by linarith only [hS2, hE2]
    have h1 := mul_le_mul_of_nonneg_left hnum (show 0 ≤ 3 / (lam ^ 2 * V0) by positivity)
    have h2 : (3 / (lam ^ 2 * V0)) * ((487 / 2400 : ℝ) * N) ≤
        (3 / ((23 / 20 : ℝ) * N)) * ((487 / 2400 : ℝ) * N) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith only [hN])
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hN]) hlam2V
    have h3 : (3 / ((23 / 20 : ℝ) * N)) * ((487 / 2400 : ℝ) * N) = 487 / 920 := by
      have hNne : N ≠ 0 := by linarith only [hN]
      field_simp [hNne]; ring
    linarith only [h1, h2, h3]
  change _ ≤ gaussianScore3 d m z V0 k at hmono
  linarith only [hmono, hvs_term, hmean_term]

#print axioms joint_cauchy_schwarz
#print axioms joint_minkowski_finset
#print axioms joint_varShift_le
#print axioms log_bounds_20000
#print axioms joint_meanLoss_L2_le
#print axioms gaussianScore3_lower_unbounded

end
end Swarm.BBFM7.OuterDependentMoments
