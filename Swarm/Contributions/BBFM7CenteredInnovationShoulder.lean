import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Scalar support for research/BBFM7/notes/centered-innovation-small-tilt.md.
The probability law, moment ratio comparison, Fourier integrals and interval
certificate are not formalized here. This is not a proof of the target.
-/
namespace Swarm.BBFM7.CenteredInnovationShoulder

open scoped BigOperators

theorem positive_part_pay (a e m : ℝ) (he : 0 ≤ e) (hem : e ≤ m) :
    a * e ≤ max 0 a * m := by
  by_cases h : 0 ≤ a
  · rw [max_eq_right h]
    exact mul_le_mul_of_nonneg_left hem h
  · rw [max_eq_left (le_of_not_ge h), zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) he

theorem centered_innovation_budget {ι : Type*} (s : Finset ι)
    (E K M T : ι → ℝ) (mu2 h : ℝ)
    (hm : ∀ i ∈ s, 0 ≤ E i ∧ E i ≤ M i)
    (hs : mu2 ≤ ∑ i ∈ s, (K i + 2 * T i) * E i) :
    mu2 - 2*h*(∑ i ∈ s, E i) + h^2 ≤
      h^2 + ∑ i ∈ s, max 0 (K i + 2*T i - 2*h) * M i := by
  have hp :
      (∑ i ∈ s, (K i + 2*T i - 2*h) * E i) ≤
        ∑ i ∈ s, max 0 (K i + 2*T i - 2*h) * M i := by
    apply Finset.sum_le_sum
    intro i hi
    exact positive_part_pay _ _ _ (hm i hi).1 (hm i hi).2
  have hr :
      (∑ i ∈ s, (K i + 2*T i - 2*h) * E i) =
        (∑ i ∈ s, (K i + 2*T i)*E i) - 2*h*(∑ i ∈ s, E i) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hr] at hp
  linarith only [hs, hp]

theorem gap_to_turan (a b c t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hs : a+c = (2-t)*b) : t/2*b^2 ≤ b^2-a*c := by
  have htprod := mul_nonneg ht (sub_nonneg.mpr ht2)
  have hp : (2-t)^2 ≤ 4-2*t := by nlinarith only [htprod]
  have hp' := mul_le_mul_of_nonneg_right hp (sq_nonneg b)
  have hsq := congrArg (fun x : ℝ => x^2) hs
  nlinarith only [hp', hsq, sq_nonneg (a-c)]

#print axioms positive_part_pay
#print axioms centered_innovation_budget
#print axioms gap_to_turan

end Swarm.BBFM7.CenteredInnovationShoulder
