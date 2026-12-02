import Swarm.Contributions.BBFM7BinomialMomentTransfer
import Swarm.Contributions.BBFM7UniformBlockBound
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset

namespace Swarm.BBFM7.BinomialMoments

lemma tailRatio_decrease (M i t : ℕ) (hi : i ≤ M) (ht : t < M) :
    tailRatio M i (t+1) ≤ tailRatio M i t := by
  by_cases hit : t+1 ≤ i
  · have hu : (0 : ℚ) < (M : ℚ) - t := by
      exact sub_pos.mpr (by exact_mod_cast ht)
    have huv : (i : ℚ) - t ≤ (M : ℚ) - t := by
      exact sub_le_sub_right (by exact_mod_cast hi) _
    have hs := ratio_step M i t ht (by omega)
    have hh := mul_le_mul_of_nonneg_right huv (ratio_nonneg M i t)
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left hn hu
    linarith only [hs, hh, hlt]
  · rw [ratio_zero M i (t+1) (by omega)]
    exact ratio_nonneg M i t

theorem normalizedMoment_increase (m r : ℕ) (w : ℕ → ℚ)
    (hr : r < m) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    normalizedMoment m r w ≤ normalizedMoment m (r+1) w := by
  rw [normalized_eq_tailMixture m r w (by omega),
    normalized_eq_tailMixture m (r+1) w (by omega)]
  unfold tailMixture
  apply Finset.sum_le_sum
  intro i hi
  have h := tailRatio_decrease (m+1) i (r+1)
    (by have := mem_range.mp hi; omega) (by omega)
  exact mul_le_mul_of_nonneg_left (by linarith) (delta_nonneg w hw hw0 i)

lemma binomialMoment_nonneg (m r : ℕ) (w : ℕ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ binomialMoment m r w := by
  unfold binomialMoment
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (by unfold chooseQ; positivity) (hw i)

/-- Relative step bound from monotonicity of normalized moments. -/
theorem binomialMoment_ratio_step (m r : ℕ) (w : ℕ → ℚ)
    (hr : r < m) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    ((m : ℚ) - r) * binomialMoment m r w ≤
      ((r : ℚ) + 2) * binomialMoment m (r+1) w := by
  have hp : 0 < chooseQ (m+1) (r+1) := by
    unfold chooseQ
    exact_mod_cast Nat.choose_pos (by omega : r+1 ≤ m+1)
  have hq : 0 < chooseQ (m+1) (r+2) := by
    unfold chooseQ
    exact_mod_cast Nat.choose_pos (by omega : r+2 ≤ m+1)
  have hnorm := normalizedMoment_increase m r w hr hw hw0
  unfold normalizedMoment at hnorm
  have hcross := (div_le_div_iff₀ hp hq).mp hnorm
  have hstep := choose_step_cast (m+1) (r+1) (by omega)
  have he : chooseQ (m+1) (r+2) * ((r : ℚ) + 2) =
      chooseQ (m+1) (r+1) * ((m : ℚ) - r) := by
    unfold chooseQ
    push_cast at hstep
    nlinarith only [hstep]
  have hmul := mul_le_mul_of_nonneg_right hcross
    (show 0 ≤ (r : ℚ) + 2 by positivity)
  by_contra! hn
  have hn' := mul_lt_mul_of_pos_right hn hp
  have he' := congrArg (fun x : ℚ => x * binomialMoment m r w) he
  nlinarith only [hn', hmul, he']

end Swarm.BBFM7.BinomialMoments

namespace Swarm.BBFM7.UniformEdge

/-- A strict moment margin transfers through multiplicative coefficient error. -/
theorem strict_turan_of_bounds
    (A B C X Y Z q rho : ℚ)
    (hq : 0 < q) (hrho : rho < q^2)
    (hA0 : 0 ≤ A) (hC0 : 0 ≤ C) (hX0 : 0 ≤ X)
    (hY : 0 < Y) (hB : Y ≤ B)
    (hA : q*A ≤ X) (hC : q*C ≤ Z)
    (hmargin : X*Z ≤ rho*Y^2) : A*C < B^2 := by
  have hm := mul_le_mul hA hC (mul_nonneg hq.le hC0) hX0
  have hleft : q^2*(A*C) ≤ X*Z := by nlinarith only [hm]
  have hright := mul_lt_mul_of_pos_right hrho (show 0 < Y^2 by positivity)
  have hB2 : Y^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ B+Y by linarith)]
  have hq2 : 0 < q^2 := by positivity
  have hcmp : q^2*(A*C) < q^2*Y^2 := lt_of_le_of_lt
    (hleft.trans hmargin) hright
  have hlt : A*C < Y^2 := (mul_lt_mul_iff_right₀ hq2).mp hcmp
  exact hlt.trans_le hB2

/-- The uniform cubic-range constants leave strict slack in the moment margin. -/
theorem cubic_margin (K t : ℚ) (hK : 1 ≤ K) (ht : 0 ≤ t)
    (hbudget : 8*K*t ≤ 1) :
    0 < 1-3*t ∧ 1-1/K < (1-3*t)^2 := by
  have hKpos : 0 < K := by linarith
  have hKt := mul_le_mul_of_nonneg_right hK ht
  have ht8 : 8*t ≤ 1 := by nlinarith only [hKt, hbudget]
  have hq : 0 < 1-3*t := by linarith
  have hsq : 0 ≤ (3*t)^2 := sq_nonneg _
  have h6 : 6*K*t < 1 := by
    have h0 := mul_nonneg hKpos.le ht
    nlinarith only [hbudget, h0]
  have h6' : 6*t < 1/K := by
    apply (lt_div_iff₀ hKpos).2
    nlinarith only [h6]
  exact ⟨hq, by nlinarith only [hsq, h6']⟩

end Swarm.BBFM7.UniformEdge

#print axioms Swarm.BBFM7.UniformEdge.strict_turan_of_bounds
#print axioms Swarm.BBFM7.UniformEdge.cubic_margin
