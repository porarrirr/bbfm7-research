import Swarm.Contributions.BBFM7CubicEdgeTransfer
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Polynomial

namespace Swarm.BBFM7.BinomialMoments

/-- Exact enumeration of subsets of j disjoint pairs by the number of occupied pairs. -/
lemma pairedChoose (j r : ℕ) :
    ((2*j).choose r : ℚ) =
      ∑ a ∈ range (r+1),
        (j.choose a : ℚ) * (a.choose (r-a) : ℚ) * (2 : ℚ)^(a-(r-a)) := by
  let f (a : ℕ) : ℚ := if a ≤ r then
    (j.choose a : ℚ) * (a.choose (r-a) : ℚ) * (2 : ℚ)^(a-(r-a)) else 0
  have he : ((1+X : ℚ[X])^(2*j)) = (X*(X+C 2)+1)^j := by
    rw [pow_mul]
    congr 1
    rw [C_ofNat 2]
    ring
  calc
    _ = ∑ a ∈ range (j+1), f a := by
      rw [← Polynomial.coeff_one_add_X_pow ℚ (2*j) r, he, add_pow, finsetSum_coeff]
      apply sum_congr rfl
      intro a ha
      simp only [one_pow, mul_one, ← C_eq_natCast, coeff_mul_C, mul_pow,
        coeff_X_pow_mul']
      by_cases har : a ≤ r
      · simp only [f, if_pos har, coeff_X_add_C_pow]
        ring
      · simp [f, har]
    _ = ∑ a ∈ range (max j r+1), f a := by
      apply sum_subset (range_mono (by omega))
      intro a ha hnot
      have hja : j < a := by
        simp only [mem_range, not_lt] at hnot
        omega
      simp [f, Nat.choose_eq_zero_of_lt hja]
    _ = ∑ a ∈ range (r+1), f a := by
      symm
      apply sum_subset (range_mono (by omega))
      intro a ha hnot
      have hra : ¬ a ≤ r := by
        simp only [mem_range, not_lt] at hnot
        omega
      simp [f, hra]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      have har : a ≤ r := by have := mem_range.mp ha; omega
      simp [f, har]

lemma pairedChoose_reflect (j r : ℕ) :
    ((2*j).choose r : ℚ) =
      ∑ d ∈ range (r+1),
        (j.choose (r-d) : ℚ) * ((r-d).choose d : ℚ) * (2 : ℚ)^(r-2*d) := by
  rw [pairedChoose]
  rw [← sum_range_reflect (fun a => (j.choose a : ℚ) *
    (a.choose (r-a) : ℚ) * (2 : ℚ)^(a-(r-a))) (r+1)]
  apply sum_congr rfl
  intro d hd
  have hdr : d ≤ r := by have := mem_range.mp hd; omega
  have h1 : r+1-1-d=r-d := by omega
  have h2 : r-(r-d)=d := by omega
  have h3 : r-d-d=r-2*d := by omega
  simp only [h1, h2, h3]

def leadingMoment (m r : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (m+1), ((2*j).choose r : ℚ) * w j

/-- Exact expansion into binomial moments. The term d=0 is the scaled moment. -/
theorem leadingMoment_expand (m r : ℕ) (w : ℕ → ℚ) :
    leadingMoment m r w =
      ∑ d ∈ range (r+1), ((r-d).choose d : ℚ) *
        (2 : ℚ)^(r-2*d) * binomialMoment m (r-d) w := by
  unfold leadingMoment binomialMoment chooseQ
  calc
    _ = ∑ j ∈ range (m+1), ∑ d ∈ range (r+1),
        (j.choose (r-d) : ℚ) * ((r-d).choose d : ℚ) *
          (2 : ℚ)^(r-2*d) * w j := by
      apply sum_congr rfl
      intro j hj
      rw [pairedChoose_reflect, sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring

theorem leadingMoment_nonneg (m r : ℕ) (w : ℕ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ leadingMoment m r w := by
  unfold leadingMoment
  exact sum_nonneg fun j _ => mul_nonneg (by positivity) (hw j)

theorem leadingMoment_lower (m r : ℕ) (w : ℕ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    scaledMoment m r w ≤ leadingMoment m r w := by
  rw [leadingMoment_expand]
  have h := Finset.single_le_sum
    (s := range (r+1))
    (f := fun d => ((r-d).choose d : ℚ) * (2 : ℚ)^(r-2*d) *
      binomialMoment m (r-d) w)
    (fun d _ => mul_nonneg (by positivity) (binomialMoment_nonneg m _ w hw))
    (show 0 ∈ range (r+1) by simp)
  simpa [scaledMoment] using h

end Swarm.BBFM7.BinomialMoments

#print axioms Swarm.BBFM7.BinomialMoments.leadingMoment_expand
