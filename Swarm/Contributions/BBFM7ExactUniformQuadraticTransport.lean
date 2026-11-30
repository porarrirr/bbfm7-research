import BBFM.Binary.Results
import Mathlib.Tactic

/-!
# Exact three-uniform quadratic transport

The polynomial identity below is the exact smoothing mechanism, replacing
Fourier approximation in the companion research note. The weighted lemma
is the finite subprobability transport step. The source path law,
conditional-moment bounds and integer certificate are not formalized here.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.ExactUniformQuadraticTransport

noncomputable def mask (L : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range L, X ^ i

lemma mask_succ (L : ℕ) : mask (L + 1) = mask L + X ^ L := by
  simp [mask, Finset.sum_range_succ]

lemma one_sub_mul_mask (L : ℕ) : (1 - X) * mask L = 1 - X ^ L := by
  induction L with
  | zero => simp [mask]
  | succ L ih =>
      rw [mask_succ, mul_add, ih, pow_succ]
      ring

/-- Two centered differences of three uniform masks are exactly the
coarse-scale two differences and a single uniform mask. No limiting
argument or signed quotient is used. -/
theorem three_uniform_transport (L : ℕ) (P : ℤ[X]) :
    (1 - X)^2 * (P.comp (X^L) * mask L ^ 3) =
      (((1 - X)^2 * P).comp (X^L)) * mask L := by
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp]
  calc
    _ = ((1 - X) * mask L)^2 * (P.comp (X^L) * mask L) := by ring
    _ = _ := by rw [one_sub_mul_mask]; ring

/-- A pointwise quadratic envelope transports through arbitrary positive
subprobability weights with a single second-moment payment. -/
theorem quadratic_envelope_transport {ι : Type*} (s : Finset ι)
    (w d x : ι → ℝ) (B R S : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, B * (R - (x i)^2) ≤ d i)
    (hS : (∑ i ∈ s, w i * (x i)^2) ≤ S) :
    B * (R * (∑ i ∈ s, w i) - S) ≤ ∑ i ∈ s, w i * d i := by
  have hsum : (∑ i ∈ s, w i * (B * (R - (x i)^2))) ≤
      ∑ i ∈ s, w i * d i :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi))
  have heq : (∑ i ∈ s, w i * (B * (R - (x i)^2))) =
      B * (R * (∑ i ∈ s, w i) - ∑ i ∈ s, w i * (x i)^2) := by
    calc
      _ = ∑ i ∈ s, B * (R * w i - w i * (x i)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [heq] at hsum
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hS _) hB).trans hsum

#print axioms three_uniform_transport
#print axioms quadratic_envelope_transport

end Swarm.BBFM7.ExactUniformQuadraticTransport
