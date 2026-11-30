import Mathlib

/-!
# Reflected dyadic refinement: metric budget

The signed nonlocal-defect sum admits a cancellation argument using a
triangle inequality for the binomial wedge.  These are independent
finite-sum and local-algebra lemmas, not a terminal BBFM7 result.
-/

open Finset
open scoped BigOperators

namespace BBFM7.ReflectedWedgeMetric

private theorem sum_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i * g j) =
      (∑ i ∈ s, f i) * (∑ j ∈ s, g j) := by
  calc
    _ = ∑ i ∈ s, f i * (∑ j ∈ s, g j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_mul]

/-- The antisymmetric part of the ordered-pair sum is a rank-two expression. -/
theorem antisymmetric_sum {ι : Type*} (s : Finset ι) (d l K : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s,
        (K j - K i) * (d i * l j - l i * d j)) =
      2 * ((∑ i ∈ s, d i) * (∑ i ∈ s, K i * l i) -
           (∑ i ∈ s, K i * d i) * (∑ i ∈ s, l i)) := by
  calc
    _ = (∑ i ∈ s, ∑ j ∈ s, d i * (K j * l j)) -
        (∑ i ∈ s, ∑ j ∈ s, (K i * d i) * l j) -
        (∑ i ∈ s, ∑ j ∈ s, l i * (K j * d j)) +
        (∑ i ∈ s, ∑ j ∈ s, (K i * l i) * d j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [sum_prod]
      ring

/-- Cross-center charges are paid by same-side defects and central bridges.
The hypotheses do not require an anti-diagonal monotonicity condition on
the input. -/
theorem metric_budget {ι : Type*} (s : Finset ι) (d l K : ι → ℝ)
    (H C : ι → ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hl : ∀ i ∈ s, 0 ≤ l i)
    (hH : ∀ i ∈ s, ∀ j ∈ s,
      0 ≤ H i j * |d i * l j - l i * d j| +
        (K j - K i) * (d i * l j - l i * d j))
    (hC : ∀ i ∈ s, ∀ j ∈ s, C i j ≤ K i + K j) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, H i j * |d i * l j - l i * d j|) / 2 +
      2 * (∑ i ∈ s, d i) * (∑ i ∈ s, K i * l i) -
      ∑ i ∈ s, ∑ j ∈ s, C i j * d i * l j := by
  have hs : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (H i j * |d i * l j - l i * d j| +
        (K j - K i) * (d i * l j - l i * d j)) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact hH i hi j hj
  simp only [Finset.sum_add_distrib] at hs
  rw [antisymmetric_sum s d l K] at hs
  have hc :
      (∑ i ∈ s, ∑ j ∈ s, C i j * d i * l j) ≤
        (∑ i ∈ s, K i * d i) * (∑ i ∈ s, l i) +
        (∑ i ∈ s, d i) * (∑ i ∈ s, K i * l i) := by
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, (K i + K j) * d i * l j := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hC i hi j hj) (hd i hi)) (hl j hj)
      _ = (∑ i ∈ s, ∑ j ∈ s, (K i * d i) * l j) +
          (∑ i ∈ s, ∑ j ∈ s, d i * (K j * l j)) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by simp only [sum_prod]
  linarith only [hs, hc]

/-- The ordered triangle inequality suffices: only the direction
K(i)-K(j) <= H(i,j) for i<j is needed. -/
theorem ordered_pointwise {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (d l K : ι → ℝ) (H : ι → ι → ℝ)
    (hsym : ∀ i j, H i j = H j i)
    (hD : ∀ i ∈ s, ∀ j ∈ s, i < j →
      0 ≤ d i * l j - l i * d j)
    (htri : ∀ i ∈ s, ∀ j ∈ s, i < j → K i - K j ≤ H i j) :
    ∀ i ∈ s, ∀ j ∈ s,
      0 ≤ H i j * |d i * l j - l i * d j| +
        (K j - K i) * (d i * l j - l i * d j) := by
  intro i hi j hj
  rcases lt_trichotomy i j with hij | he | hji
  · rw [abs_of_nonneg (hD i hi j hj hij)]
    have hp := mul_nonneg
      (show 0 ≤ H i j + (K j - K i) by linarith only [htri i hi j hj hij])
      (hD i hi j hj hij)
    linarith only [hp]
  · subst j
    simp [mul_comm]
  · have heq : d i * l j - l i * d j = -(d j * l i - l j * d i) := by ring
    rw [heq, abs_neg, hsym i j, abs_of_nonneg (hD j hj i hi hji)]
    have hp := mul_nonneg
      (show 0 ≤ H j i + (K i - K j) by linarith only [htri j hj i hi hji])
      (hD j hj i hi hji)
    linarith only [hp]

/-- With two central differences there is an extra bridge charge.
A triangle inequality pays it from the central edge. -/
theorem metric_budget_two_bridges {ι : Type*} (s : Finset ι)
    (d l A B : ι → ℝ) (H C : ι → ι → ℝ) (q w : ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hl : ∀ i ∈ s, 0 ≤ l i) (hq : 0 ≤ q)
    (hH : ∀ i ∈ s, ∀ j ∈ s,
      0 ≤ H i j * |d i * l j - l i * d j| +
        ((A j + B j) / 2 - (A i + B i) / 2) *
          (d i * l j - l i * d j))
    (hC : ∀ i ∈ s, ∀ j ∈ s,
      C i j ≤ (A i + B i) / 2 + (A j + B j) / 2)
    (hAB : ∀ i ∈ s, B i ≤ A i + 2 * w) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, H i j * |d i * l j - l i * d j|) / 2 +
      (∑ i ∈ s, d i) * (∑ i ∈ s, (A i + B i) * l i) -
      (∑ i ∈ s, ∑ j ∈ s, C i j * d i * l j) +
      q * (∑ i ∈ s, (A i - B i) * d i) +
      2 * (∑ i ∈ s, d i) * q * w := by
  have hb := metric_budget s d l (fun i => (A i + B i) / 2) H C hd hl hH hC
  have he : (∑ i ∈ s, (A i + B i) / 2 * l i) =
      (∑ i ∈ s, (A i + B i) * l i) / 2 := by
    calc
      _ = ∑ i ∈ s, ((A i + B i) * l i) / 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
  dsimp only at hb
  rw [he] at hb
  have hbridge :
      -(2 * w * (∑ i ∈ s, d i)) ≤ ∑ i ∈ s, (A i - B i) * d i := by
    calc
      _ = ∑ i ∈ s, (-2 * w) * d i := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (by linarith only [hAB i hi]) (hd i hi)
  have hpay := mul_le_mul_of_nonneg_left hbridge hq
  linarith only [hb, hpay]

/-- The nonlocal PC defect in center-adapted coordinates. -/
theorem defect_coordinates (p z i j a b u v : ℝ) :
    p * (b * u - a * v) - (j - i) * (b - a) * (v - u) =
      (b - a) * (p * (u + v) / 2 + (z - j) * (v - u)) -
      (p * (a + b) / 2 + (z - i) * (b - a)) * (v - u) := by
  ring

/-- Reflection preserves the difference and reverses the center coordinate. -/
theorem reflection_coordinates (p z i a b : ℝ) :
    p * (-b - a) / 2 + (z - (2 * z - i)) * (-a - (-b)) =
      -(p * (a + b) / 2 + (z - i) * (b - a)) := by
  ring

/-- The rank-two expression of a binomial wedge follows from the two
adjacent Pascal summands at each index.  The identities hold at zero
extended boundary indices as well. -/
theorem wedge_pascal (L x y ux vx uy vy bx by_ : ℝ)
    (hx : ux + vx = bx) (hy : uy + vy = by_)
    (hvx : L * vx = x * bx) (hvy : L * vy = y * by_) :
    L * (vx * uy - ux * vy) = (x - y) * bx * by_ := by
  calc
    _ = L * (vx * (uy + vy) - (ux + vx) * vy) := by ring
    _ = (L * vx) * by_ - bx * (L * vy) := by rw [← hx, ← hy]; ring
    _ = _ := by rw [hvx, hvy]; ring

/-- Reciprocal convexity implies the triangle inequality for the wedge
W(i,j) = (j-i) b(i)b(j). -/
theorem wedge_triangle (i t j a b c : ℝ)
    (hit : i ≤ t) (htj : t ≤ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hmid : 0 < a → 0 < c → 0 < b)
    (hsec : 0 < a → 0 < b → 0 < c →
      (j - i) / b ≤ (j - t) / a + (t - i) / c) :
    (j - i) * a * c ≤ (t - i) * a * b + (j - t) * b * c := by
  rcases eq_or_lt_of_le ha with ha0 | ha'
  · rw [← ha0]
    simp only [mul_zero, zero_mul, zero_add]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr htj) hb) hc with hc0 | hc'
  · rw [← hc0]
    simp only [mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hit) ha) hb
  have hb' := hmid ha' hc'
  have h := mul_le_mul_of_nonneg_right (hsec ha' hb' hc') (show 0 ≤ a * b * c by positivity)
  have hleft : (j - i) / b * (a * b * c) = (j - i) * a * c := by
    field_simp [ne_of_gt hb']
    <;> ring
  have hright : ((j - t) / a + (t - i) / c) * (a * b * c) =
      (t - i) * a * b + (j - t) * b * c := by
    field_simp [ne_of_gt ha', ne_of_gt hc']
    <;> ring
  rwa [hleft, hright] at h

/-- Local log-concavity gives local convexity of the reciprocal sequence. -/
theorem reciprocal_midpoint (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h : a * c ≤ b ^ 2) :
    2 / b ≤ 1 / a + 1 / c := by
  have h1 : 4 * a * c ≤ (a + c)^2 := by nlinarith [sq_nonneg (a-c)]
  have h2 : 4*a^2*c^2 ≤ b^2*(a+c)^2 := calc
    _ = (4*a*c)*(a*c) := by ring
    _ ≤ (4*a*c)*b^2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = b^2*(4*a*c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
  have h3 : 2*a*c ≤ b*(a+c) := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < 2*a*c+b*(a+c) by positivity)
    nlinarith only [hp,h2]
  have he : (1/a+1/c)* (a*b*c) = b*(a+c) := by field_simp [ne_of_gt ha, ne_of_gt hc] <;> ring
  have hf : (2/b)*(a*b*c) = 2*a*c := by field_simp [ne_of_gt hb] <;> ring
  apply le_of_mul_le_mul_right _ (show 0 < a*b*c by positivity)
  rw [he,hf]
  exact h3

/-- Exact boundary-binomial algebra: for L=x+t, q=x+1-t the
central clipping margin has a positive factorization. -/
theorem clipping_margin_identity (x t : ℝ) (hx : x + 1 ≠ 0)
    (hx' : x + 2 ≠ 0) (ht : t + 1 ≠ 0) :
    (x+t)*(x+1-t)/(x+1) - x/(t+1) +
      t*(t-1)/((x+1)*(x+2)) =
      t*(x+1-t)*(x+t+1)/((x+2)*(t+1)) := by
  field_simp [hx, hx', ht]
  <;> ring

end BBFM7.ReflectedWedgeMetric
