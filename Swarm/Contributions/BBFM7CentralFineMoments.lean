import Swarm.Contributions.BBFM7CentralPathLaw
import Swarm.Contributions.BBFM7AlgebraicFineMoments
import Swarm.Contributions.BBFM7CentralMomentPayment
import Swarm.Contributions.BBFM7CentralIntervalChain
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Unconditional fine-mean deficit and fine-variance bounds on the actual path law

Bridges `BBFM7CentralPathLaw`, `BBFM7AlgebraicFineMoments`,
`BBFM7JointLagMoments`, and `BBFM7CentralMomentPayment` to prove, without any
lag-independence or surrogate-distribution assumption:

1. The logistic drift inequality `0 ≤ p_i - p_{i+1} ≤ delta_i / 4`
   for all `0 < z ≤ 1` with `3/8 ≤ z^(2^s)`.
2. Exact replacement formulas for `fineMean` and `fineVariance` on every
   admissible literal path `γ`.
3. Unconditional path-law second-moment bounds:
   - `E[d(γ)^2] ≤ 1`
   - `E[fineVariance(γ) / W^2] ≤ (M + 1) / 2 + 1`
   - `E[l_{s-1}(γ)^2] ≤ 9`
   - `Pr(a(γ) < M - 32) ≤ 63 * (4/9)^65`
   - `E[pathStopCost(γ)] ≤ 16 * 63 * (4/9)^257`.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential
open Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential.Stopped
open Swarm.BBFM7.AlgebraicCentralMoment
open Swarm.BBFM7.CentralMomentPayment
open Swarm.BBFM7.CentralPathLaw
open scoped BigOperators

namespace Swarm.BBFM7.CentralFineMoments

noncomputable section

/-- Logistic mean-value inequality: for `0 < u ≤ 1`,
`0 ≤ bitProb u - bitProb (u^2) ≤ (-Real.log u) / 4`. -/
lemma bitProb_diff_bounds (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ bitProb u - bitProb (u ^ 2) ∧ bitProb u - bitProb (u ^ 2) ≤ (-Real.log u) / 4 := by
  constructor
  · unfold bitProb
    have h1 : 0 < 1 + u := by linarith
    have h2 : 0 < 1 + u ^ 2 := by positivity
    rw [sub_nonneg, div_le_div_iff₀ h2 h1]
    nlinarith
  · by_cases hu_eq : u = 1
    · subst hu_eq; simp [bitProb]
    · have hult : u < 1 := lt_of_le_of_ne hu1 hu_eq
      set x : ℝ := -Real.log u
      have hx_pos : 0 < x := by
        dsimp [x]
        linarith [Real.log_neg hu0 hult]
      have hx2 : x < 2 * x := by linarith
      let g : ℝ → ℝ := (fun t => 1 + Real.exp t)⁻¹
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(Real.exp t) / (1 + Real.exp t) ^ 2) t := by
        intro t
        have hpos : (1 + Real.exp t) ≠ 0 := by positivity
        have h1 : HasDerivAt (fun s => 1 + Real.exp s) (Real.exp t) t :=
          (Real.hasDerivAt_exp t).const_add 1
        simpa only [neg_div] using h1.inv hpos
      have hg_cont : ContinuousOn g (Set.Icc x (2 * x)) :=
        fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun t => -(Real.exp t) / (1 + Real.exp t) ^ 2)
        hx2 hg_cont (fun t _ => hg_deriv t)
      have hslope_le : (g x - g (2 * x)) / x ≤ 1 / 4 := by
        have h1 : g x - g (2 * x) = -(g (2 * x) - g x) := by ring
        have h2 : (2 * x - x) = x := by ring
        rw [h2] at hc
        rw [h1, neg_div, ← hc, neg_div, neg_neg]
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (1 + Real.exp c) ^ 2) (by norm_num)]
        nlinarith [sq_nonneg (Real.exp c - 1)]
      have hgx : g x = bitProb u := by
        dsimp [g, x, bitProb]
        rw [Real.exp_neg, Real.exp_log hu0]
        field_simp [ne_of_gt hu0]; ring
      have hg2x : g (2 * x) = bitProb (u ^ 2) := by
        dsimp [g, x, bitProb]
        have h2e : Real.exp (2 * -Real.log u) = (u ^ 2)⁻¹ := by
          rw [show 2 * -Real.log u = -(2 * Real.log u) by ring, Real.exp_neg,
            show 2 * Real.log u = ((2 : ℕ) : ℝ) * Real.log u by norm_num,
            ← Real.log_pow, Real.exp_log (pow_pos hu0 2)]
        rw [h2e]
        field_simp [ne_of_gt (pow_pos hu0 2)]; ring
      rw [hgx, hg2x, div_le_iff₀ hx_pos] at hslope_le
      linarith

/-- Elementary logistic drift bound: for `0 < z ≤ 1` with `3/8 ≤ z^(2^s)` and `i < s`,
`0 ≤ bitProb (z^(2^i)) - bitProb (z^(2^(i+1))) ≤ ((2^i : ℝ) / (2^s : ℝ)) / 4`. -/
theorem logistic_drift_bound (s i : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3 / 8 ≤ z ^ (2 ^ s)) :
    0 ≤ bitProb (z ^ (2 ^ i)) - bitProb (z ^ (2 ^ (i + 1))) ∧
    bitProb (z ^ (2 ^ i)) - bitProb (z ^ (2 ^ (i + 1))) ≤ ((2 : ℝ) ^ i / (2 : ℝ) ^ s) / 4 := by
  have hu0 : 0 < z ^ (2 ^ i) := pow_pos hz _
  have hu1 : z ^ (2 ^ i) ≤ 1 := pow_le_one₀ hz.le hz1
  have hsq : z ^ (2 ^ (i + 1)) = (z ^ (2 ^ i)) ^ 2 := by
    rw [← pow_mul, pow_succ]
  rw [hsq]
  obtain ⟨hnn, hup⟩ := bitProb_diff_bounds (z ^ (2 ^ i)) hu0 hu1
  refine ⟨hnn, hup.trans ?_⟩
  have hlog_y : -Real.log (z ^ (2 ^ s)) ≤ 1 := by
    have hexp : (8 / 3 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hlog83 : Real.log (8 / 3 : ℝ) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      exact hexp
    have hlog38 : -1 < Real.log (3 / 8 : ℝ) := by
      have hinv : (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ := by norm_num
      rw [hinv, Real.log_inv]
      linarith
    have hmono : Real.log (3 / 8 : ℝ) ≤ Real.log (z ^ (2 ^ s)) :=
      Real.log_le_log (by norm_num) hy
    linarith
  have hratio : -Real.log (z ^ (2 ^ i)) = ((2 : ℝ) ^ i / (2 : ℝ) ^ s) * (-Real.log (z ^ (2 ^ s))) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
    field_simp [h2s]
  have hdelta_nn : 0 ≤ (2 : ℝ) ^ i / (2 : ℝ) ^ s := by positivity
  have h1u : -Real.log (z ^ (2 ^ i)) ≤ (2 : ℝ) ^ i / (2 : ℝ) ^ s := by
    calc -Real.log (z ^ (2 ^ i))
        = ((2 : ℝ) ^ i / (2 : ℝ) ^ s) * (-Real.log (z ^ (2 ^ s))) := hratio
      _ ≤ ((2 : ℝ) ^ i / (2 : ℝ) ^ s) * 1 := mul_le_mul_of_nonneg_left hlog_y hdelta_nn
      _ = (2 : ℝ) ^ i / (2 : ℝ) ^ s := mul_one _
  linarith

/-- Reference all-zero-lag fine mean `∑_{i < s} 2 * m_i * 2^i * p_i`. -/
def refFineMean (m s : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range s, 2 * (levelRow i m : ℝ) * (2 : ℝ) ^ i * bitProb (z ^ (2 ^ i))

lemma refFineMean_eq_central (m s : ℕ) (z : ℝ) :
    refFineMean m s z = CentralIntervalChain.fineMean m s z := by
  unfold refFineMean CentralIntervalChain.fineMean CentralIntervalChain.fineTerm
    CentralIntervalChain.probability bitProb
  apply Finset.sum_congr rfl
  intro i _
  rw [levelRow_eq_div]
  push_cast
  ring

/-- Normalized fine-mean deficit `(mu_f(z) - fineMean(γ)) / 2^s`. -/
def fineDeficit (m q s : ℕ) (z : ℝ) (γ : List ℕ) : ℝ :=
  (refFineMean m s z - fineMean z (pathS γ q) (pathL m γ) s) / (2 : ℝ) ^ s

/-- Normalized fine variance `fineVariance(γ) / (2^s)^2`. -/
def fineVarScaled (m q s : ℕ) (z : ℝ) (γ : List ℕ) : ℝ :=
  fineVariance z (pathS γ q) (pathL m γ) s / ((2 : ℝ) ^ s) ^ 2

/-- Exact fine-mean replacement identity on any admissible path `γ`. -/
theorem fineDeficit_formula (m q s : ℕ) (hs : 1 ≤ s) (hq : q ≤ 2) (z : ℝ) (γ : List ℕ)
    (hj : ∀ r < s, pathJ γ r ≤ levelRow r m)
    (hqj : q = 0 ∨ 1 ≤ pathJ γ 0) :
    fineDeficit m q s z γ =
      (∑ i ∈ Finset.range s,
        (2 * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) *
          (bitProb (z ^ (2 ^ i)) - bitProb (z ^ (2 ^ (i + 1))))) * (pathL m γ i : ℝ)) +
      (q : ℝ) * bitProb z / (2 : ℝ) ^ s := by
  unfold fineDeficit refFineMean fineMean levelMean
  rw [← Finset.sum_sub_distrib]
  have hsum :
      (∑ i ∈ Finset.range s,
          (2 * (levelRow i m : ℝ) * (2 : ℝ) ^ i * bitProb (z ^ (2 ^ i)) -
            ((pathS γ q i : ℝ) * (2 : ℝ) ^ i * bitProb (z ^ (2 ^ i)) +
              (pathL m γ i : ℝ) * (2 : ℝ) ^ (i + 1) * bitProb (z ^ (2 ^ (i + 1)))))) =
      (∑ i ∈ Finset.range s,
          2 * (2 : ℝ) ^ i * (bitProb (z ^ (2 ^ i)) - bitProb (z ^ (2 ^ (i + 1)))) *
            (pathL m γ i : ℝ)) +
        (q : ℝ) * bitProb z := by
    have hsplit :
        ∀ i ∈ Finset.range s,
          2 * (levelRow i m : ℝ) * (2 : ℝ) ^ i * bitProb (z ^ (2 ^ i)) -
            ((pathS γ q i : ℝ) * (2 : ℝ) ^ i * bitProb (z ^ (2 ^ i)) +
              (pathL m γ i : ℝ) * (2 : ℝ) ^ (i + 1) * bitProb (z ^ (2 ^ (i + 1)))) =
          2 * (2 : ℝ) ^ i * (bitProb (z ^ (2 ^ i)) - bitProb (z ^ (2 ^ (i + 1)))) *
            (pathL m γ i : ℝ) +
          (if i = 0 then (q : ℝ) * bitProb z else 0) := by
      intro i hi
      have hir : i < s := Finset.mem_range.mp hi
      have hjr := hj i hir
      have hl_cast : (pathL m γ i : ℝ) = (levelRow i m : ℝ) - (pathJ γ i : ℝ) := by
        unfold pathL
        exact Nat.cast_sub hjr
      by_cases hi0 : i = 0
      · subst hi0
        have hq2 : q ≤ 2 * pathJ γ 0 := by rcases hqj with rfl | h1 <;> omega
        have hs_cast : (pathS γ q 0 : ℝ) = 2 * (pathJ γ 0 : ℝ) - (q : ℝ) := by
          unfold pathS
          simp only [↓reduceIte]
          rw [Nat.cast_sub hq2]
          push_cast; ring
        rw [hs_cast, hl_cast]
        simp only [↓reduceIte, pow_zero, pow_one]
        ring
      · have hs_cast : (pathS γ q i : ℝ) = 2 * (pathJ γ i : ℝ) := by
          unfold pathS
          simp only [hi0, ↓reduceIte, Nat.sub_zero]
          push_cast; ring
        rw [hs_cast, hl_cast, ite_eq_right hi0]
        rw [pow_succ]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_range.mpr (by omega : 0 < s))]
  rw [hsum, add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma fineDeficit_nonneg (m q s : ℕ) (hs : 1 ≤ s) (hq : q ≤ 2) (z : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hy : 3 / 8 ≤ z ^ (2 ^ s)) (γ : List ℕ)
    (hj : ∀ r < s, pathJ γ r ≤ levelRow r m) (hqj : q = 0 ∨ 1 ≤ pathJ γ 0) :
    0 ≤ fineDeficit m q s z γ := by
  rw [fineDeficit_formula m q s hs hq z γ hj hqj]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    have hd := (logistic_drift_bound s i z hz hz1 hy).1
    positivity
  · unfold bitProb; positivity

private lemma sum_two_pow (k : ℕ) : (∑ i ∈ Finset.range k, (2 : ℝ) ^ i) = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Pointwise bound on `fineVarScaled`:
`fineVariance(γ) / W^2 ≤ (M + 1) / 2 + ∑_{i < s} (2^i / W)^2 * l_i`. -/
theorem fineVarScaled_le (m q s : ℕ) (z : ℝ) (hz : 0 ≤ z) (γ : List ℕ)
    (hj : ∀ r < s, pathJ γ r ≤ levelRow r m) :
    fineVarScaled m q s z γ ≤
      ((levelRow s m : ℝ) + 1) / 2 +
        ∑ i ∈ Finset.range s, ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * (pathL m γ i : ℝ) := by
  have hbv : ∀ t : ℝ, 0 ≤ t → 0 ≤ bitVar t ∧ bitVar t ≤ 1 / 4 := by
    intro t ht
    unfold bitVar bitProb
    have h1 : 0 < 1 + t := by linarith
    have hp0 : 0 ≤ t / (1 + t) := div_nonneg ht h1.le
    have hp1 : t / (1 + t) ≤ 1 := (div_le_one h1).2 (by linarith)
    constructor
    · exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
    · nlinarith [sq_nonneg (t / (1 + t) - 1 / 2)]
  have hterm :
      ∀ i ∈ Finset.range s,
        levelVariance z (pathS γ q) (pathL m γ) i / ((2 : ℝ) ^ s) ^ 2 ≤
          2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * bitVar (z ^ (2 ^ i)) +
            ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * (pathL m γ i : ℝ) := by
    intro i hi
    have hir := Finset.mem_range.mp hi
    have hjr := hj i hir
    have hv1 := hbv (z ^ (2 ^ i)) (pow_nonneg hz _)
    have hv2 := hbv (z ^ (2 ^ (i + 1))) (pow_nonneg hz _)
    have hs_le : (pathS γ q i : ℝ) ≤ 2 * (levelRow i m : ℝ) - 2 * (pathL m γ i : ℝ) := by
      have hnat : pathS γ q i + 2 * pathL m γ i ≤ 2 * levelRow i m := by
        unfold pathS pathL; omega
      have hcast : (pathS γ q i : ℝ) + 2 * (pathL m γ i : ℝ) ≤ 2 * (levelRow i m : ℝ) := by
        exact_mod_cast hnat
      linarith
    unfold levelVariance
    have h2s_pos : (0 : ℝ) < ((2 : ℝ) ^ s) ^ 2 := by positivity
    rw [div_le_iff₀ h2s_pos]
    have hpart1 :
        (pathS γ q i : ℝ) * ((2 : ℝ) ^ i) ^ 2 * bitVar (z ^ (2 ^ i)) ≤
          (2 * (levelRow i m : ℝ) - 2 * (pathL m γ i : ℝ)) * ((2 : ℝ) ^ i) ^ 2 *
            bitVar (z ^ (2 ^ i)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le (sq_nonneg _)) hv1.1
    have hpart2 :
        (pathL m γ i : ℝ) * ((2 : ℝ) ^ (i + 1)) ^ 2 * bitVar (z ^ (2 ^ (i + 1))) ≤
          (pathL m γ i : ℝ) * ((2 : ℝ) ^ i) ^ 2 := by
      have h4 : ((2 : ℝ) ^ (i + 1)) ^ 2 = 4 * ((2 : ℝ) ^ i) ^ 2 := by rw [pow_succ]; ring
      rw [h4]
      have hmul := mul_le_mul_of_nonneg_left hv2.2
        (show 0 ≤ (pathL m γ i : ℝ) * (4 * ((2 : ℝ) ^ i) ^ 2) by positivity)
      linarith
    have hpart3 :
        0 ≤ 2 * (pathL m γ i : ℝ) * ((2 : ℝ) ^ i) ^ 2 * bitVar (z ^ (2 ^ i)) := by
      have := hv1.1; positivity
    have hident :
        (2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * bitVar (z ^ (2 ^ i)) +
          ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * (pathL m γ i : ℝ)) * ((2 : ℝ) ^ s) ^ 2 =
        2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i) ^ 2 * bitVar (z ^ (2 ^ i)) +
          (pathL m γ i : ℝ) * ((2 : ℝ) ^ i) ^ 2 := by
      have h2snz : ((2 : ℝ) ^ s) ^ 2 ≠ 0 := ne_of_gt h2s_pos
      field_simp [h2snz]
    rw [hident]
    linarith
  have hsum_le :
      fineVarScaled m q s z γ ≤
        (∑ i ∈ Finset.range s,
          2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * bitVar (z ^ (2 ^ i))) +
        ∑ i ∈ Finset.range s, ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * (pathL m γ i : ℝ) := by
    unfold fineVarScaled fineVariance
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  have href :
      (∑ i ∈ Finset.range s,
        2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * bitVar (z ^ (2 ^ i))) ≤
      ((levelRow s m : ℝ) + 1) / 2 := by
    have h1 :
        (∑ i ∈ Finset.range s,
          2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * bitVar (z ^ (2 ^ i))) ≤
        ∑ i ∈ Finset.range s, (((levelRow s m : ℝ) + 1) / 2) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) := by
      apply Finset.sum_le_sum
      intro i _
      have hv := (hbv (z ^ (2 ^ i)) (pow_nonneg hz _)).2
      have hmi : (levelRow i m : ℝ) * (2 : ℝ) ^ i ≤ ((levelRow s m : ℝ) + 1) * (2 : ℝ) ^ s := by
        rw [levelRow_eq_div, levelRow_eq_div]
        have hnat1 : m / 2 ^ i * 2 ^ i ≤ m := Nat.div_mul_le_self m (2 ^ i)
        have hnat2 : m < (m / 2 ^ s + 1) * 2 ^ s := by
          have := Nat.lt_div_mul_add (a := m) (b := 2 ^ s) (by positivity)
          linarith
        have hnat : m / 2 ^ i * 2 ^ i ≤ (m / 2 ^ s + 1) * 2 ^ s := by omega
        exact_mod_cast hnat
      have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      have hratio : (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ≤ (levelRow s m : ℝ) + 1 := by
        rw [mul_div_assoc', div_le_iff₀ h2s]
        exact hmi
      have hstep :
          2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * bitVar (z ^ (2 ^ i)) ≤
          2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      have hstep2 :
          2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 * (1 / 4) =
            ((levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s)) * (((2 : ℝ) ^ i / (2 : ℝ) ^ s) / 2) := by
        ring
      rw [hstep2] at hstep
      have hstep3 :
          ((levelRow i m : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s)) * (((2 : ℝ) ^ i / (2 : ℝ) ^ s) / 2) ≤
            ((levelRow s m : ℝ) + 1) * (((2 : ℝ) ^ i / (2 : ℝ) ^ s) / 2) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      linarith
    have hgeom : (∑ i ∈ Finset.range s, (2 : ℝ) ^ i / (2 : ℝ) ^ s) ≤ 1 := by
      rw [← Finset.sum_div, sum_two_pow, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)]
      linarith
    calc
      _ ≤ ∑ i ∈ Finset.range s, (((levelRow s m : ℝ) + 1) / 2) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) := h1
      _ = (((levelRow s m : ℝ) + 1) / 2) * ∑ i ∈ Finset.range s, (2 : ℝ) ^ i / (2 : ℝ) ^ s := by
          rw [← Finset.mul_sum]
      _ ≤ (((levelRow s m : ℝ) + 1) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = ((levelRow s m : ℝ) + 1) / 2 := mul_one _
  linarith

/-- Helper: convert `List.sum` of `l.map f` to `∑ idx : Fin l.length, f l[idx]`. -/
lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ idx : Fin l.length, f l[idx] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ (n := t.length) (f := fun idx : Fin (t.length + 1) => f (a :: t)[idx])

/-- Helper: `∑ i ∈ range s, (2^i / 2^s)^2 ≤ 1 / 3`. -/
lemma dyadic_ratio_sq_sum_le (s : ℕ) :
    (∑ i ∈ Finset.range s, ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2) ≤ 1 / 3 := by
  have hrev :
      (∑ i ∈ Finset.range s, ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2) =
        ∑ j ∈ Finset.range s, (1 / 4 : ℝ) ^ (j + 1) := by
    refine Finset.sum_bij (fun i _ => s - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    · intro i1 hi1 i2 hi2 heq
      have := Finset.mem_range.mp hi1; have := Finset.mem_range.mp hi2; omega
    · intro j hj
      refine ⟨s - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), ?_⟩
      have := Finset.mem_range.mp hj; omega
    · intro i hi
      have hir : i < s := Finset.mem_range.mp hi
      have hpow : (2 : ℝ) ^ s = (2 : ℝ) ^ i * (2 : ℝ) ^ (s - 1 - i + 1) := by
        rw [← pow_add, show i + (s - 1 - i + 1) = s by omega]
      rw [hpow, div_pow, mul_pow]
      have h2i : ((2 : ℝ) ^ i) ^ 2 ≠ 0 := by positivity
      have h4 : (1 / 4 : ℝ) ^ (s - 1 - i + 1) = 1 / ((2 : ℝ) ^ (s - 1 - i + 1)) ^ 2 := by
        rw [one_div, inv_pow, ← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h4]
      field_simp [h2i]
  rw [hrev]
  exact dyadic_square_sum s

/-- Unconditional marginal second-moment bound `E[l_i^2] ≤ 9` on the actual path list. -/
theorem actual_lag_sq_le_nine (s i m q : ℕ) (hi : i < s) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3 / 8 ≤ z ^ (2 ^ s)) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    wavg Finset.univ (fun idx : Fin P.length => pathWeight z m q s m P[idx])
      (fun idx => (pathL m P[idx] i : ℝ) ^ 2) ≤ 9 := by
  intro P
  unfold wavg
  rw [← list_map_sum_eq_fin_sum P (fun γ => pathWeight z m q s m γ * (pathL m γ i : ℝ) ^ 2)]
  rw [pathList_expect_eq_pathExpect s i m m q hi le_rfl hq hb z hz.le (fun l => (l : ℝ) ^ 2)]
  have hf : ∀ r ≤ i, 3 / 5 ≤ levelTilt r z ∧ levelTilt r z ≤ 1 ∧ 3 / 8 ≤ (levelTilt r z) ^ 2 := by
    intro r hr
    exact fine_tilt_range s z hz hz1 hy r (by omega)
  exact (actual_joint_lag_moments i m (if q = 0 then 0 else 1) z hf).2

/-- Unconditional fine-mean deficit second-moment bound `E[d(γ)^2] ≤ 1` on the
actual path law, with no lag-independence assumption. -/
theorem actual_fine_deficit_sq_le_one (s m q : ℕ) (hs : 1 ≤ s) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3 / 8 ≤ z ^ (2 ^ s)) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    wavg Finset.univ (fun idx : Fin P.length => pathWeight z m q s m P[idx])
      (fun idx => (fineDeficit m q s z P[idx]) ^ 2) ≤ 1 := by
  intro P
  let w : Fin P.length → ℝ := fun idx => pathWeight z m q s m P[idx]
  have hw : ∀ idx ∈ (Finset.univ : Finset (Fin P.length)), 0 ≤ w idx := by
    intro idx _
    exact pathWeight_nonneg z hz.le m q s m le_rfl hq hb P[idx]
  have hsum1 : (∑ idx ∈ (Finset.univ : Finset (Fin P.length)), w idx) ≤ 1 := by
    rw [← list_map_sum_eq_fin_sum P (pathWeight z m q s m),
      pathWeight_sum_eq_one s m m q hs le_rfl hq hb z hz.le]
  let a : ℕ → ℝ := fun i =>
    2 * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) * (bitProb (z ^ (2 ^ i)) - bitProb (z ^ (2 ^ (i + 1))))
  have ha : ∀ i ∈ Finset.range s, 0 ≤ a i := by
    intro i _
    have hd := (logistic_drift_bound s i z hz hz1 hy).1
    dsimp [a]; positivity
  have ha6 : (∑ i ∈ Finset.range s, a i) ≤ 1 / 6 := by
    calc
      (∑ i ∈ Finset.range s, a i)
        ≤ ∑ i ∈ Finset.range s, (1 / 2 : ℝ) * ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hd := (logistic_drift_bound s i z hz hz1 hy).2
          dsimp [a]
          have hnn : 0 ≤ (2 : ℝ) ^ i / (2 : ℝ) ^ s := by positivity
          nlinarith
      _ = (1 / 2 : ℝ) * ∑ i ∈ Finset.range s, ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * (1 / 3) :=
          mul_le_mul_of_nonneg_left (dyadic_ratio_sq_sum_le s) (by norm_num)
      _ = 1 / 6 := by norm_num
  have hdel : 0 ≤ (q : ℝ) * bitProb z / (2 : ℝ) ^ s ∧ (q : ℝ) * bitProb z / (2 : ℝ) ^ s ≤ 1 / 2 := by
    unfold bitProb
    have hp_le : z / (1 + z) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2s_ge : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      exact_mod_cast this
    have hq_le : (q : ℝ) ≤ 2 := by exact_mod_cast hq
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [div_nonneg hz.le (show 0 ≤ 1 + z by linarith)]
  have hlag : ∀ i ∈ Finset.range s,
      wavg Finset.univ w (fun idx => (pathL m P[idx] i : ℝ) ^ 2) ≤ 9 := by
    intro i hi
    exact actual_lag_sq_le_nine s i m q (Finset.mem_range.mp hi) hq hb z hz hz1 hy
  have hcongr :
      wavg Finset.univ w (fun idx => (fineDeficit m q s z P[idx]) ^ 2) =
      wavg Finset.univ w (fun idx =>
        (wavg (Finset.range s) a (fun i => (pathL m P[idx] i : ℝ)) +
          (q : ℝ) * bitProb z / (2 : ℝ) ^ s) ^ 2) := by
    apply avg_congr
    intro idx _
    have hba : (if q = 0 then 0 else 1) ≤ m := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp [hq0] at hb ⊢; exact hb
    have hmem : P[idx] ∈ pathList s m m (if q = 0 then 0 else 1) := List.getElem_mem idx.isLt
    have hadm := mem_pathList_admissible s m m (if q = 0 then 0 else 1) hba le_rfl hmem
    have hqj : q = 0 ∨ 1 ≤ pathJ P[idx] 0 := by
      by_cases hq0 : q = 0
      · left; exact hq0
      · right; simpa [hq0] using hadm.2.2.1 hs
    rw [fineDeficit_formula m q s hs hq z P[idx] hadm.2.1 hqj]
    rfl
  rw [hcongr]
  exact fine_deficit Finset.univ (Finset.range s) w a
    (fun idx i => (pathL m P[idx] i : ℝ)) ((q : ℝ) * bitProb z / (2 : ℝ) ^ s)
    hw ha hsum1 ha6 hdel.1 hdel.2 hlag

/-- Unconditional fine-variance bound `E[fineVariance(γ) / W^2] ≤ (M + 1) / 2 + 1`
on the actual path law, with no lag-independence assumption. -/
theorem actual_fine_variance_le (s m q : ℕ) (hs : 1 ≤ s) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3 / 8 ≤ z ^ (2 ^ s)) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    wavg Finset.univ (fun idx : Fin P.length => pathWeight z m q s m P[idx])
      (fun idx => fineVarScaled m q s z P[idx]) ≤ ((levelRow s m : ℝ) + 1) / 2 + 1 := by
  intro P
  let w : Fin P.length → ℝ := fun idx => pathWeight z m q s m P[idx]
  have hw : ∀ idx ∈ (Finset.univ : Finset (Fin P.length)), 0 ≤ w idx := by
    intro idx _
    exact pathWeight_nonneg z hz.le m q s m le_rfl hq hb P[idx]
  have hsum1 : (∑ idx ∈ (Finset.univ : Finset (Fin P.length)), w idx) ≤ 1 := by
    rw [← list_map_sum_eq_fin_sum P (pathWeight z m q s m),
      pathWeight_sum_eq_one s m m q hs le_rfl hq hb z hz.le]
  let a : ℕ → ℝ := fun i => ((2 : ℝ) ^ i / (2 : ℝ) ^ s) ^ 2
  have ha : ∀ i ∈ Finset.range s, 0 ≤ a i := fun i _ => sq_nonneg _
  have hlag : ∀ i ∈ Finset.range s,
      wavg Finset.univ w (fun idx => (pathL m P[idx] i : ℝ) ^ 2) ≤ 9 := by
    intro i hi
    exact actual_lag_sq_le_nine s i m q (Finset.mem_range.mp hi) hq hb z hz hz1 hy
  have hV : ∀ idx ∈ (Finset.univ : Finset (Fin P.length)),
      fineVarScaled m q s z P[idx] ≤
        ((levelRow s m : ℝ) + 1) / 2 + wavg (Finset.range s) a (fun i => (pathL m P[idx] i : ℝ)) := by
    intro idx _
    have hba : (if q = 0 then 0 else 1) ≤ m := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp [hq0] at hb ⊢; exact hb
    have hmem : P[idx] ∈ pathList s m m (if q = 0 then 0 else 1) := List.getElem_mem idx.isLt
    have hadm := mem_pathList_admissible s m m (if q = 0 then 0 else 1) hba le_rfl hmem
    exact fineVarScaled_le m q s z hz.le P[idx] hadm.2.1
  exact fine_variance Finset.univ (Finset.range s) w a
    (fun idx i => (pathL m P[idx] i : ℝ)) (fun idx => fineVarScaled m q s z P[idx])
    (((levelRow s m : ℝ) + 1) / 2)
    hw ha hsum1 (by positivity) (dyadic_ratio_sq_sum_le s) hlag hV

/-- Unconditional cutoff-failure probability `Pr(a(γ) < M - 32) ≤ 63 * (4/9)^65`
on the actual path list. -/
theorem actual_cutoff_fail_prob (s m q : ℕ) (hs : 1 ≤ s) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3 / 8 ≤ z ^ (2 ^ s)) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    (∑ idx : Fin P.length,
      if pathCoarse m P[idx] < levelRow s m - 32 then pathWeight z m q s m P[idx] else 0) ≤
      63 * (4 / 9 : ℝ) ^ 65 := by
  intro P
  have hba : (if q = 0 then 0 else 1) ≤ m := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp [hq0] at hb ⊢; exact hb
  have hle :
      (∑ idx : Fin P.length,
        if pathCoarse m P[idx] < levelRow s m - 32 then pathWeight z m q s m P[idx] else 0) ≤
      ∑ idx : Fin P.length,
        pathWeight z m q s m P[idx] * (if 65 ≤ pathL m P[idx] (s - 1) then (1 : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro idx _
    have hw := pathWeight_nonneg z hz.le m q s m le_rfl hq hb P[idx]
    by_cases hcut : pathCoarse m P[idx] < levelRow s m - 32
    · have hmem : P[idx] ∈ pathList s m m (if q = 0 then 0 else 1) := List.getElem_mem idx.isLt
      have hl : 65 ≤ pathL m P[idx] (s - 1) :=
        cutoff_fail_implies_last_lag s m m (if q = 0 then 0 else 1) hs hba le_rfl hmem hcut
      rw [ite_eq_left hcut, ite_eq_left hl, mul_one]
    · rw [ite_eq_right hcut]
      have h01 : (0 : ℝ) ≤ if 65 ≤ pathL m P[idx] (s - 1) then 1 else 0 := by
        by_cases h65 : 65 ≤ pathL m P[idx] (s - 1)
        · rw [ite_eq_left h65]; norm_num
        · rw [ite_eq_right h65]
      exact mul_nonneg hw h01
  refine hle.trans ?_
  rw [← list_map_sum_eq_fin_sum P
    (fun γ => pathWeight z m q s m γ * (if 65 ≤ pathL m γ (s - 1) then (1 : ℝ) else 0))]
  rw [pathList_expect_eq_pathExpect s (s - 1) m m q (by omega) le_rfl hq hb z hz.le
    (fun l => if 65 ≤ l then (1 : ℝ) else 0)]
  have hf : ∀ r ≤ s - 1, 3 / 5 ≤ levelTilt r z ∧ levelTilt r z ≤ 1 ∧ 3 / 8 ≤ (levelTilt r z) ^ 2 := by
    intro r hr
    exact fine_tilt_range s z hz hz1 hy r (by omega)
  exact tail_probability_le (s - 1) m (if q = 0 then 0 else 1) 65 z hf

/-- Unconditional first-deficiency stopped cost `E[(W / 2^τ)^3 1_{τ < s}] ≤ 16 * 63 * (4/9)^257`
on the actual path list. -/
theorem actual_first_deficiency_cost (s m q : ℕ) (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3 / 8 ≤ z ^ (2 ^ s)) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    (∑ idx : Fin P.length, pathWeight z m q s m P[idx] * pathStopCost s m P[idx]) ≤
      16 * 63 * (4 / 9 : ℝ) ^ 257 := by
  intro P
  rw [← list_map_sum_eq_fin_sum P (fun γ => pathWeight z m q s m γ * pathStopCost s m γ)]
  rw [pathList_stopCost_eq_firstCost s m m q hs le_rfl hq hb z hz.le]
  have hm : 2 ^ s * levelRow s m ≤ m := by
    rw [levelRow_eq_div, mul_comm]
    exact Nat.div_mul_le_self m (2 ^ s)
  exact actual_first_deficiency_budget s m (if q = 0 then 0 else 1) (levelRow s m) hM hm z hz hz1 hy

end

#print axioms logistic_drift_bound
#print axioms actual_fine_deficit_sq_le_one
#print axioms actual_fine_variance_le
#print axioms actual_cutoff_fail_prob
#print axioms actual_first_deficiency_cost

end Swarm.BBFM7.CentralFineMoments
