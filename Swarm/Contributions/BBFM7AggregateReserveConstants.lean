import Swarm.Contributions.BBFM7AggregateReserve

/-! Instantiate the joint tail at the dyadic retained-variance cutoff
of the aggregate-variance saddle argument. The only reference-variance
inputs are the deterministic inequalities isolated in the reference
variance task. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel.AggregateReserve
open JointMoments

noncomputable def strideSquare (i : ℕ) : ℝ := ((2:ℝ)^i)^2
noncomputable def strideSum (r : ℕ) : ℝ :=
  ∑ i ∈ range (r+1), strideSquare i

lemma strideSum_pos (r : ℕ) : 0 < strideSum r := by
  unfold strideSum
  have h : (1:ℝ) ≤ ∑ i ∈ range (r+1), strideSquare i := by
    have hh := Finset.single_le_sum
      (f := strideSquare) (fun i _ => sq_nonneg ((2:ℝ)^i))
      (show 0 ∈ range (r+1) by simp)
    simpa [strideSquare] using hh
  linarith

lemma strideSum_exact (r : ℕ) : 3*strideSum r = 4*strideSquare r-1 := by
  induction r with
  | zero => norm_num [strideSum,strideSquare]
  | succ r ih =>
    have he : strideSum (r+1) = strideSum r+strideSquare (r+1) := by
      unfold strideSum
      rw [Finset.sum_range_succ]
    have hh : strideSquare (r+1) = 4*strideSquare r := by
      unfold strideSquare
      rw [pow_succ]
      ring
    rw [he,hh]
    linarith only [ih]

lemma strideSum_upper (r : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hr : (2:ℝ)^r ≤ 8*L) :
    strideSum r ≤ (256/3)*L^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ 8*L+(2:ℝ)^r by positivity)
  have he := strideSum_exact r
  unfold strideSquare at he
  nlinarith only [h,he]

/-- The actual removed-reference-variance upper proxy R in #143. -/
noncomputable def lost (r : ℕ) (z : ℝ) (xs : ℕ → ℕ) : ℝ :=
  2*∑ i ∈ range (r+1), strideSquare i*prob (levelTilt i z)*(xs i:ℝ)

theorem actual_lost_tail (d m b r : ℕ) (hr : r ≤ d)
    (z : ℝ) (hz : 0 < z) (h1 : z ≤ 1)
    (V N L : ℝ) (hL : 1 ≤ L) (hN : 0 ≤ N)
    (hstride : (2:ℝ)^r ≤ 8*L) (hV : N*L^2/2 ≤ V) :
    joint d m m b z (fun xs => if V/8 < lost r z xs then 1 else 0) ≤
      6*Real.exp (-3*N/16384) := by
  let c : ℕ → ℝ := fun i => strideSquare i/strideSum r
  have hS := strideSum_pos r
  have hc : ∀ i ∈ range (r+1), 0 ≤ c i := by
    intro i _
    exact div_nonneg (sq_nonneg ((2:ℝ)^i)) hS.le
  have hC : (∑ i ∈ range (r+1), c i) = 1 := by
    dsimp [c]
    rw [← Finset.sum_div]
    change strideSum r/strideSum r = 1
    exact div_self hS.ne'
  have hi : ∀ i ∈ range (r+1), i ≤ d := by
    intro i hm
    have hh := Finset.mem_range.mp hm
    omega
  have he (xs : ℕ → ℕ) :
      (∑ i ∈ range (r+1), c i*(prob (levelTilt i z)*(xs i:ℝ)/2)) =
        lost r z xs/(4*strideSum r) := by
    calc
      _ = (∑ i ∈ range (r+1), strideSquare i*prob (levelTilt i z)*(xs i:ℝ))/
          (2*strideSum r) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [c]
        field_simp [hS.ne'] <;> ring
      _ = _ := by
        unfold lost
        field_simp [hS.ne'] <;> ring
  have hh := aggregate_tail d m b z hz h1 (range (r+1)) c hi hc hC
    (V/(32*strideSum r))
  have hf : (fun xs : ℕ → ℕ => if V/(32*strideSum r) <
        ∑ i ∈ range (r+1), c i*(prob (levelTilt i z)*(xs i:ℝ)/2)
        then (1:ℝ) else 0) =
      (fun xs : ℕ → ℕ => if V/8 < lost r z xs then (1:ℝ) else 0) := by
    funext xs
    rw [he]
    have hiff : V/(32*strideSum r) < lost r z xs/(4*strideSum r) ↔
        V/8 < lost r z xs := by
      rw [lt_div_iff₀ (show 0 < 4*strideSum r by positivity)]
      rw [show V/(32*strideSum r)*(4*strideSum r) = V/8 by
        field_simp [hS.ne'] <;> ring]
    rw [hiff]
  rw [hf] at hh
  have hSupper := strideSum_upper r L hL hstride
  have hT : 3*N/16384 ≤ V/(32*strideSum r) := by
    apply (le_div_iff₀ (show 0 < 32*strideSum r by positivity)).2
    have h := mul_le_mul_of_nonneg_left hSupper hN
    nlinarith only [h,hV]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hT])) (by norm_num))

noncomputable def bitVariance (z : ℝ) : ℝ := prob z*(1-prob z)

lemma bitVariance_le_prob (z : ℝ) : bitVariance z ≤ prob z := by
  unfold bitVariance
  nlinarith only [sq_nonneg (prob z)]

lemma bitVariance_quarter (z : ℝ) : bitVariance z ≤ 1/4 := by
  unfold bitVariance
  nlinarith only [sq_nonneg (prob z-1/2)]

noncomputable def referenceLow (r m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range (r+1), 2*(levelRow i m:ℝ)*strideSquare i*bitVariance (levelTilt i z)

noncomputable def retainedLow (r m : ℕ) (z : ℝ) (xs : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range (r+1),
    2*((levelRow i m:ℝ)-(xs i:ℝ))*strideSquare i*bitVariance (levelTilt i z)

/-- Original unit-bit variance, before deletions, pays at most R for
merges. The inequality holds pointwise, not merely in expectation. -/
theorem retained_ge (r m : ℕ) (z : ℝ) (xs : ℕ → ℕ) :
    referenceLow r m z-lost r z xs ≤ retainedLow r m z xs := by
  unfold referenceLow lost retainedLow
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_left (bitVariance_le_prob (levelTilt i z))
    (show 0 ≤ 2*strideSquare i*(xs i:ℝ) by
      unfold strideSquare
      positivity)
  nlinarith only [hh]

/-- Each deleted original unit bit pays at most 1/4; an omitted bit
of stride ≤ 8L pays at most 16 L². -/
lemma two_unit_deletions (q : ℕ) (hq : q ≤ 2) (z : ℝ) :
    (q:ℝ)*bitVariance z ≤ 1/2 := by
  have h := mul_le_mul_of_nonneg_left (bitVariance_quarter z)
    (show 0 ≤ (q:ℝ) by positivity)
  have hq' : (q:ℝ) ≤ 2 := by exact_mod_cast hq
  linarith only [h,hq']

lemma one_omission (w L z : ℝ) (hw : 0 ≤ w) (hL : 1 ≤ L)
    (h : w ≤ 8*L) : w^2*bitVariance z ≤ 16*L^2 := by
  have hh := mul_le_mul_of_nonneg_left (bitVariance_quarter z) (sq_nonneg w)
  have hsq := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 8*L+w by linarith)
  nlinarith only [hh,hsq]

/-- The remaining variance, even with two further individual omissions,
is at least 5V/6 on the complement of the aggregate bad event. -/
theorem actual_retained_reserve (r m q : ℕ) (hq : q ≤ 2)
    (z : ℝ) (xs : ℕ → ℕ) (V N L w₁ w₂ z₁ z₂ : ℝ)
    (hL : 1 ≤ L) (hN : 65536 ≤ N) (hV : N*L^2/2 ≤ V)
    (hV0 : 49/50*V ≤ referenceLow r m z)
    (hgood : lost r z xs ≤ V/8)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hc₁ : w₁ ≤ 8*L) (hc₂ : w₂ ≤ 8*L) :
    5/6*V ≤ retainedLow r m z xs-(q:ℝ)*bitVariance z-
      w₁^2*bitVariance z₁-w₂^2*bitVariance z₂ := by
  have hret := retained_ge r m z xs
  have hdel := two_unit_deletions q hq z
  have ho₁ := one_omission w₁ L z₁ hw₁ hL hc₁
  have ho₂ := one_omission w₂ L z₂ hw₂ hL hc₂
  have hbig : 32768*L^2 ≤ V := by
    have hh := mul_le_mul_of_nonneg_right hN (sq_nonneg L)
    linarith only [hh,hV]
  have hL2 : 1 ≤ L^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L+1 by linarith)]
  linarith only [hret,hdel,ho₁,ho₂,hbig,hL2,hV0,hgood]

#print axioms actual_lost_tail
#print axioms actual_retained_reserve

end Swarm.BBFM7.SourcePathKernel.AggregateReserve
