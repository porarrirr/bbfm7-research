import Swarm.Contributions.BBFM7AggregateLoss
import Mathlib.Data.Complex.BigOperators

/-! Exact transport from the *same* conditional law used in the lag
moment estimates to the signed complex Fourier evaluation. -/
open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.SourcePathKernel.JointFourier
open JointMoments JointMoments.AggregateLoss

noncomputable section

def evalC (t : ℂ) : ℤ[X] →+* ℂ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℂ) t

lemma evalC_X (t : ℂ) : evalC t X = t := Polynomial.eval₂_X _ _

lemma evalC_comp_square (t : ℂ) (P : ℤ[X]) :
    evalC t (P.comp (X^2)) = evalC (t^2) P := by
  change (P.comp (X^2)).eval₂ (Int.castRingHom ℂ) t =
    P.eval₂ (Int.castRingHom ℂ) (t^2)
  rw [Polynomial.eval₂_comp', Polynomial.eval₂_pow', Polynomial.eval₂_X]

def localR (z : ℝ) (m j : ℕ) : ℝ :=
  (1+z)^(2*j)*(1+z^2)^(m-j)

def localC (t : ℂ) (m j : ℕ) : ℂ :=
  (1+t)^(2*j)*(1+t^2)^(m-j)

def localRatio (z : ℝ) (t : ℂ) (m j : ℕ) : ℂ :=
  localC t m j / (localR z m j : ℂ)

lemma localR_pos (z : ℝ) (hz : 0 ≤ z) (m j : ℕ) :
    0 < localR z m j := by
  unfold localR
  positivity

lemma evalC_block (t : ℂ) (m j : ℕ) (hj : j ≤ m) :
    evalC t (sourceBlock m j) =
      localC t m j * evalC (t^2) (prefixNumerator (m/2) (j/2)) := by
  rw [source_block_two_level m j hj]
  simp only [map_mul, map_pow, map_add, map_one, evalC_X, evalC_comp_square, localC]

/-- Normalized complex product of the actual original and merged bits.
The successive complex points are t, t², t⁴, ...; the successive real
normalizing points are z, z², z⁴, .... -/
def charProduct : ℕ → ℕ → ℝ → ℂ → (ℕ → ℕ) → ℂ
  | 0, _, _, _, _ => 1
  | d+1, m, z, t, l =>
    localRatio z t m (m-l 0) *
      charProduct d (m/2) (z^2) (t^2) (fun i => l (i+1))

lemma localRatio_bit_product (z : ℝ) (t : ℂ) (m j : ℕ) :
    localRatio z t m j =
      ((1+t)/(1+(z:ℂ)))^(2*j) *
      ((1+t^2)/(1+(z:ℂ)^2))^(m-j) := by
  simp only [localRatio, localC, localR, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
    div_pow]
  ring

/-- Exact termwise cancellation of the real block likelihood against
the child's normalizer. No complex division by the polynomial at t. -/
lemma cancel_term (z : ℝ) (t c : ℂ) (m j : ℕ)
    (hz : 0 ≤ z) (hj : j ≤ m) :
    mass z (sourceBlock m j) *
      (((c * localRatio z t m j) *
        evalC (t^2) (prefixNumerator (m/2) (j/2))).re /
        mass (z^2) (prefixNumerator (m/2) (j/2))) =
      (c * evalC t (sourceBlock m j)).re := by
  have hR := localR_pos z hz m j
  have hS := mass_prefix_positive (m/2) (j/2) (by omega) (z^2) (sq_nonneg z)
  have hRC : (localR z m j : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hC : (localR z m j : ℂ) *
      ((c * localRatio z t m j) * evalC (t^2) (prefixNumerator (m/2) (j/2))) =
      c * (localC t m j * evalC (t^2) (prefixNumerator (m/2) (j/2))) := by
    unfold localRatio
    field_simp [hRC]
    <;> ring
  have hr := congrArg Complex.re hC
  rw [Complex.re_ofReal_mul] at hr
  rw [mass_block m j hj, evalC_block t m j hj]
  change (localR z m j * mass (z^2) (prefixNumerator (m/2) (j/2))) * _ = _
  calc
    _ = localR z m j *
        ((c * localRatio z t m j) *
          evalC (t^2) (prefixNumerator (m/2) (j/2))).re := by
      field_simp [hS.ne']
      <;> ring
    _ = _ := hr

/-- The complete original path law is exactly the normalized
complex evaluation. The arbitrary multiplier c carries the outer
Fourier phase through the induction. Only an exhausting depth and
nonnegative real tilt are needed. -/
theorem prefix_joint_eval (d m a : ℕ) (hm : m < 2^d) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (t c : ℂ) :
    jointExpect d m a 0 z (fun l => (c * charProduct d m z t l).re) =
      (c * evalC t (prefixNumerator m a)).re /
        mass z (prefixNumerator m a) := by
  induction d generalizing m a z t c with
  | zero =>
    have hp := (paths_eq_prefix 0 m a hm ha).symm
    change prefixNumerator m a = 1 at hp
    simp [jointExpect, charProduct, hp]
  | succ d ih =>
    have hhalf : m/2 < 2^d := by
      rw [pow_succ] at hm
      omega
    rw [jointExpect, conditional]
    unfold weighted
    simp only [Nat.sub_zero, mul_one]
    rw [excess_total_source m a ha z]
    congr 1
    calc
      _ = ∑ e ∈ range (a+1), (c * evalC t (sourceBlock m (a-e))).re := by
        apply Finset.sum_congr rfl
        intro e he
        have hea : e ≤ a := by have := mem_range.mp he; omega
        have hj : a-e ≤ m := by omega
        have hlag : m-(m-a+e) = a-e := by omega
        have hc := ih (m/2) ((a-e)/2) hhalf (by omega) (z^2)
          (sq_nonneg z) (t^2) (c * localRatio z t m (a-e))
        have hstep :
            jointExpect d (m/2) ((m-(m-a+e))/2) 0 (z^2)
              (fun tail => (c * charProduct (d+1) m z t
                (consLag (m-a+e) tail)).re) =
            ((c * localRatio z t m (a-e)) *
              evalC (t^2) (prefixNumerator (m/2) ((a-e)/2))).re /
              mass (z^2) (prefixNumerator (m/2) ((a-e)/2)) := by
          simp only [charProduct, consLag, hlag, ← mul_assoc]
          exact hc
        rw [hstep]
        simp only [excessWeight, Nat.sub_zero, if_pos hea]
        exact cancel_term z t c m (a-e) hz hj
      _ = ∑ j ∈ range (a+1), (c * evalC t (sourceBlock m j)).re := by
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun j => (c * evalC t (sourceBlock m j)).re) (a+1))
      _ = _ := by
        rw [prefixNumerator_eq_blocks m a ha, map_sum, Finset.mul_sum, Complex.re_sum]

theorem source_joint_eval (d m : ℕ) (hm : m < 2^d)
    (z : ℝ) (hz : 0 ≤ z) (t c : ℂ) :
    jointExpect d m m 0 z (fun l => (c * charProduct d m z t l).re) =
      (c * evalC t (numB (2*m))).re / mass z (numB (2*m)) := by
  have h := prefix_joint_eval d m m hm le_rfl z hz t c
  simpa only [prefixNumerator, tailFactor_self, one_mul] using h

end
end Swarm.BBFM7.SourcePathKernel.JointFourier
