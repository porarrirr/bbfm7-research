import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
The literal reference-mean saddle overlap needed by #158/#149, #160
and #162. No analytic curvature or interval-certificate assumption enters
the endpoint inequalities. This is not the terminal conjecture.
-/

open scoped BigOperators

namespace Swarm.BBFM7.ExactSaddleOverlap

noncomputable def logistic (x : ℝ) : ℝ := 1 / (1 + Real.exp x)

lemma logistic_sub (x y : ℝ) :
    logistic x - logistic y =
      (Real.exp y - Real.exp x) / ((1 + Real.exp x) * (1 + Real.exp y)) := by
  unfold logistic
  have hx : 1 + Real.exp x ≠ 0 := by positivity
  have hy : 1 + Real.exp y ≠ 0 := by positivity
  field_simp [hx, hy]; ring

lemma logistic_antitone {x y : ℝ} (h : x ≤ y) : logistic y ≤ logistic x := by
  apply sub_nonneg.mp
  rw [logistic_sub]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (by positivity)

lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num)
    (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- A uniform secant bound, avoiding differentiation and integration. -/
lemma logistic_gap {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (y - x) / 16 ≤ logistic x - logistic y := by
  have he : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hx1 : 1 ≤ Real.exp x := by
    simpa using Real.exp_le_exp.mpr hx
  have hdelta : y - x ≤ Real.exp (y - x) - 1 := by
    linarith [Real.add_one_le_exp (y - x)]
  have hmul := mul_le_mul_of_nonneg_left hdelta (Real.exp_pos x).le
  have hprod := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hxy)
  have hnum : y - x ≤ Real.exp y - Real.exp x := by
    rw [he]
    nlinarith only [hmul, hprod]
  have hA : 1 + Real.exp x ≤ 4 := by
    linarith [Real.exp_le_exp.mpr (hxy.trans hy), exp_one_le_three]
  have hB : 1 + Real.exp y ≤ 4 := by
    linarith [Real.exp_le_exp.mpr hy, exp_one_le_three]
  have hD : (1 + Real.exp x) * (1 + Real.exp y) ≤ 16 := by
    calc
      _ ≤ (4 : ℝ) * 4 := mul_le_mul hA hB (by positivity) (by norm_num)
      _ = _ := by norm_num
  rw [logistic_sub]
  apply (le_div_iff₀ (by positivity :
    0 < (1 + Real.exp x) * (1 + Real.exp y))).2
  have hscale := mul_le_mul_of_nonneg_left hD
    (show 0 ≤ (y - x) / 16 by linarith)
  linarith only [hscale, hnum]

/-- The actual finite reference sum at lambda=N/m. -/
noncomputable def meanTerm (m i : ℕ) (N : ℝ) : ℝ :=
  2 * ((m / 2 ^ i : ℕ) : ℝ) * ((2 ^ i : ℕ) : ℝ) *
    logistic (N * ((2 ^ i : ℕ) : ℝ) / (m : ℝ))

noncomputable def referenceMean (m : ℕ) (N : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log 2 m + 1), meanTerm m i N

noncomputable def saddle (m : ℕ) (c N : ℝ) : ℝ :=
  referenceMean m N - c * (m : ℝ) / N

lemma meanTerm_antitone (m i : ℕ) {A B : ℝ} (h : A ≤ B) :
    meanTerm m i B ≤ meanTerm m i A := by
  unfold meanTerm
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply logistic_antitone
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- One actual dyadic scale in (m/1024,m/512] already pays the overlap. -/
theorem dyadic_scale (m : ℕ) (hm : 8192 ≤ m) :
    ∃ i ∈ Finset.range (Nat.log 2 m + 1),
      512 * (2 : ℕ)^i ≤ m ∧ m < 1024 * (2 : ℕ)^i := by
  let i := Nat.log 2 (m / 512)
  have hn : m / 512 ≠ 0 := by omega
  have hle : (2 : ℕ)^i ≤ m / 512 := Nat.pow_log_le_self 2 hn
  have hlt : m / 512 < 2 * (2 : ℕ)^i := by
    simpa [i, pow_succ, Nat.mul_comm] using
      (Nat.lt_pow_succ_log_self (b := 2) (by decide) (m / 512))
  have hw : (2 : ℕ)^i ≤ m := by omega
  have hi : i ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hw
  exact ⟨i, Finset.mem_range.mpr (by omega), by omega, by omega⟩

lemma floor_weight (m w : ℕ) (hw : 0 < w) (hwm : w ≤ m) :
    m ≤ 2 * (m / w) * w := by
  have hq : 1 ≤ m / w := (Nat.le_div_iff_mul_le hw).2 (by simpa using hwm)
  have hqw : w ≤ (m / w) * w := by simpa using Nat.mul_le_mul_right w hq
  have hdm : (m / w) * w + m % w = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m w
  have hmod := Nat.mod_lt m hw
  calc
    m ≤ (m / w) * w + (m / w) * w := by omega
    _ = 2 * (m / w) * w := by ring

/-- Exact lower bound for the reference mean change at the two endpoints. -/
theorem reference_mean_gap (m : ℕ) (hm : 8192 ≤ m) :
    (m : ℝ) / 128 < referenceMean m 384 - referenceMean m 512 := by
  obtain ⟨i, hi, hwle, hwlt⟩ := dyadic_scale m hm
  let w : ℕ := 2 ^ i
  have hw : 0 < w := by dsimp [w]; positivity
  have hwm : w ≤ m := by change 512 * w ≤ m at hwle; omega
  have hwle' : 512 * (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast hwle
  have hwlt' : (m : ℝ) < 1024 * (w : ℝ) := by exact_mod_cast hwlt
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
  have hweight : (m : ℝ) ≤ 2 * ((m / w : ℕ) : ℝ) * (w : ℝ) := by
    exact_mod_cast floor_weight m w hw hwm
  have hx : 0 ≤ 384 * (w : ℝ) / (m : ℝ) := by positivity
  have hxy : 384 * (w : ℝ) / (m : ℝ) ≤ 512 * (w : ℝ) / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ hmR.le
    linarith
  have hy : 512 * (w : ℝ) / (m : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hmR).2
    simpa using hwle'
  have hd := logistic_gap hx hxy hy
  have hd' : 8 * (w : ℝ) / (m : ℝ) ≤
      logistic (384 * (w : ℝ) / (m : ℝ)) -
        logistic (512 * (w : ℝ) / (m : ℝ)) := by
    convert hd using 1; ring
  have hsingle : (m : ℝ) / 128 < meanTerm m i 384 - meanTerm m i 512 := by
    change (m : ℝ) / 128 <
      2 * ((m / w : ℕ) : ℝ) * (w : ℝ) * logistic (384 * (w : ℝ) / (m : ℝ)) -
      2 * ((m / w : ℕ) : ℝ) * (w : ℝ) * logistic (512 * (w : ℝ) / (m : ℝ))
    rw [← mul_sub]
    calc
      _ < 8 * (w : ℝ) := by linarith only [hwlt']
      _ = (m : ℝ) * (8 * (w : ℝ) / (m : ℝ)) := by
        field_simp [ne_of_gt hmR]
      _ ≤ (2 * ((m / w : ℕ) : ℝ) * (w : ℝ)) *
          (8 * (w : ℝ) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hweight (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)
  unfold referenceMean
  rw [← Finset.sum_sub_distrib]
  exact hsingle.trans_le (Finset.single_le_sum
    (fun j _ => sub_nonneg.mpr (meanTerm_antitone m j (by norm_num : (384 : ℝ) ≤ 512)))
    hi)

/-- The outer endpoint lies strictly inside the image of the shoulder map. -/
theorem outer_overlap (m : ℕ) (hm : 8192 ≤ m) :
    saddle m 3 512 + (m : ℝ) / 1536 < saddle m 5 384 := by
  unfold saddle
  linarith only [reference_mean_gap m hm]

theorem inner_overlap (m : ℕ) (hm : 8192 ≤ m) :
    saddle m 5 128 < saddle m 3 128 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold saddle
  linarith

lemma continuous_logistic : Continuous logistic := by
  unfold logistic
  exact continuous_const.div (continuous_const.add Real.continuous_exp)
    (fun x => ne_of_gt (add_pos zero_lt_one (Real.exp_pos x)))

theorem continuous_referenceMean (m : ℕ) : Continuous (referenceMean m) := by
  unfold referenceMean
  apply continuous_finsetSum
  intro i _
  unfold meanTerm
  exact continuous_const.mul
    (continuous_logistic.comp ((continuous_id.mul continuous_const).div_const _))

theorem continuous_saddle (m : ℕ) (c a b : ℝ) (ha : 0 < a) :
    ContinuousOn (saddle m c) (Set.Icc a b) := by
  unfold saddle
  exact (continuous_referenceMean m).continuousOn.sub
    (continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (ha.trans_le hx.1)))

/-- Every real (therefore every integral) index between the two independently
specified boundaries has a valid shoulder parameter in [128,512].
No monotonicity of the shifted saddle itself is assumed. -/
theorem bridge_covers (m : ℕ) (hm : 8192 ≤ m) (k : ℝ)
    (hlo : saddle m 5 384 ≤ k) (hhi : k ≤ saddle m 5 128) :
    ∃ N ∈ Set.Icc (128 : ℝ) 512, saddle m 3 N = k := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hout := outer_overlap m hm
  have hlo' : saddle m 3 512 ≤ k := by linarith
  have hhi' : k ≤ saddle m 3 128 := hhi.trans (inner_overlap m hm).le
  exact intermediate_value_Icc' (by norm_num : (128 : ℝ) ≤ 512)
    (continuous_saddle m 3 128 512 (by norm_num)) ⟨hlo', hhi'⟩

end Swarm.BBFM7.ExactSaddleOverlap

#print axioms Swarm.BBFM7.ExactSaddleOverlap.reference_mean_gap
#print axioms Swarm.BBFM7.ExactSaddleOverlap.outer_overlap
#print axioms Swarm.BBFM7.ExactSaddleOverlap.bridge_covers
