import Swarm.Contributions.BBFM7AlgebraicCentralMoment

/-!
Literal fine-factor first and centered second moments. The reference
and displaced moments are derived from the polynomial exponents,
not postulated as independent conditional probability laws.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.AlgebraicCentralMoment
open Swarm.BBFM7.LiteralUniformClassification

noncomputable section

def HasMoments (P : ℝ[X]) (u v : ℝ) : Prop :=
  first P = mass P*u ∧ squareMoment P u = mass P*v

lemma moments_one : HasMoments (1 : ℝ[X]) 0 0 := by
  simp [HasMoments, squareMoment, second, first]

lemma moments_mul {P Q : ℝ[X]} {u v a b : ℝ}
    (hP : HasMoments P u v) (hQ : HasMoments Q a b) :
    HasMoments (P*Q) (u+a) (v+b) := by
  obtain ⟨h1,h2⟩ := hP
  obtain ⟨h3,h4⟩ := hQ
  constructor
  · rw [first_mul, h1, h3, map_mul]
    ring
  · rw [square_mul, h1, h2, h3, h4, map_mul]
    ring

lemma moments_pow {P : ℝ[X]} {u v : ℝ} (h : HasMoments P u v) (n : ℕ) :
    HasMoments (P^n) ((n:ℝ)*u) ((n:ℝ)*v) := by
  induction n with
  | zero => simpa using moments_one
  | succ n ih =>
    rw [pow_succ]
    convert moments_mul ih h using 1 <;> push_cast <;> ring

def bitProb (t : ℝ) : ℝ := t/(1+t)

def bitVar (t : ℝ) : ℝ := bitProb t*(1-bitProb t)

/-- Unnormalized polynomial for a single actual stride-w bit.
The equations include w=0 and t=0. -/
theorem bernoulli_moments (t : ℝ) (w : ℕ) (ht : 0 ≤ t) :
    HasMoments (1+C t*X^w) ((w:ℝ)*bitProb t) ((w:ℝ)^2*bitVar t) := by
  have hn : (1+t) ≠ 0 := by positivity
  have hm : mass (1+C t*X^w) = 1+t := by simp [mass_C, mass_X]
  have hf : first (1+C t*X^w) = t*(w:ℝ) := by
    rw [first_add, C_mul_X_pow_eq_monomial, first_monomial]
    simp [first]
  have hs (x : ℝ) :
      squareMoment (1+C t*X^w) x = x^2+t*((w:ℝ)-x)^2 := by
    rw [square_add, C_mul_X_pow_eq_monomial, square_monomial]
    simp [squareMoment, second, first]
  constructor
  · rw [hf, hm]
    unfold bitProb
    field_simp [hn]
    <;> ring
  · rw [hs, hm]
    unfold bitVar bitProb
    field_simp [hn]
    <;> ring

lemma tilt_bit (z : ℝ) (w : ℕ) :
    1+(C z*X:ℝ[X])^w = 1+C (z^w)*X^w := by
  rw [mul_pow, map_pow]

def levelMean (z : ℝ) (s l : ℕ → ℕ) (i : ℕ) : ℝ :=
  (s i:ℝ)*(2:ℝ)^i*bitProb (z^(2^i)) +
    (l i:ℝ)*(2:ℝ)^(i+1)*bitProb (z^(2^(i+1)))

def levelVariance (z : ℝ) (s l : ℕ → ℕ) (i : ℕ) : ℝ :=
  (s i:ℝ)*((2:ℝ)^i)^2*bitVar (z^(2^i)) +
    (l i:ℝ)*((2:ℝ)^(i+1))^2*bitVar (z^(2^(i+1)))

def fineMean (z : ℝ) (s l : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, levelMean z s l i

def fineVariance (z : ℝ) (s l : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, levelVariance z s l i

theorem fine_moments (z : ℝ) (hz : 0 ≤ z) (s l : ℕ → ℕ) (n : ℕ) :
    HasMoments (fine (C z*X) s l n)
      (fineMean z s l n) (fineVariance z s l n) := by
  induction n with
  | zero => simpa [fine, fineMean, fineVariance] using moments_one
  | succ n ih =>
    have hs := moments_pow (bernoulli_moments (z^((2:ℕ)^n)) ((2:ℕ)^n)
      (pow_nonneg hz _)) (s n)
    have hl := moments_pow (bernoulli_moments (z^((2:ℕ)^(n+1))) ((2:ℕ)^(n+1))
      (pow_nonneg hz _)) (l n)
    rw [fine, show 2*2^n=(2:ℕ)^(n+1) by rw [pow_succ, mul_comm],
      tilt_bit, tilt_bit]
    unfold fineMean fineVariance
    rw [sum_range_succ, sum_range_succ]
    convert moments_mul ih (moments_mul hs hl) using 1 <;>
      simp only [levelMean, levelVariance, Nat.cast_pow, Nat.cast_ofNat] <;> ring

/-- Exact total unnormalized quadratic moment at an arbitrary center,
computed from the explicit finite Bernoulli sums. -/
theorem fine_square (z : ℝ) (hz : 0 ≤ z) (s l : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    squareMoment (fine (C z*X) s l n) x =
      mass (fine (C z*X) s l n) *
        (fineVariance z s l n + (fineMean z s l n-x)^2) := by
  obtain ⟨h1,h2⟩ := fine_moments z hz s l n
  unfold squareMoment at h2 ⊢
  rw [h1] at h2 ⊢
  linarith only [h2, show
    mass (fine (C z*X) s l n) *
        (fineVariance z s l n + (fineMean z s l n-x)^2) =
      mass (fine (C z*X) s l n)*fineVariance z s l n +
      mass (fine (C z*X) s l n)*(fineMean z s l n)^2 -
      2*x*(mass (fine (C z*X) s l n)*fineMean z s l n) +
      x^2*mass (fine (C z*X) s l n) by ring]

/-- Main connection to #162 section 6: the good residual coefficient
moment is paid by the actual fine polynomial's explicit mean/variance.
This requires no hypothetical label law or separate conditional
variance premise. All means and variances in the bound are defined. -/
theorem literal_residual_payment (z p : ℝ) (s l : ℕ → ℕ) (n : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hp : p = 3/8 ∨ p = 9/10) (hpy : p ≤ z^(2^n))
    (hs : ∀ i < n, 131 ≤ s i) :
    ∃ G B : ℝ[X], Nonneg G ∧ Nonneg B ∧
      fine (C z*X) s l n = pure (2^n)^3*G + tilt (2^n) z^3*B ∧
      mass (tilt (2^n) z^3*B) ≤
        (1/(10:ℝ)^20)*mass (fine (C z*X) s l n) ∧
      ∀ x : ℝ, squareMoment G (x-3*((2^n:ℕ):ℝ)/2+3/2) ≤
        mass (fine (C z*X) s l n) *
          (fineVariance z s l n + (fineMean z s l n-x)^2) := by
  obtain ⟨G,B,hG,hB,he,hbad,hx⟩ := literal_classification_moment z p s l n hz hz1 hp hpy hs
  refine ⟨G,B,hG,hB,he,hbad,?_⟩
  intro x
  rw [← fine_square z hz.le s l n x]
  exact hx x

end

#print axioms fine_moments
#print axioms literal_residual_payment
end Swarm.BBFM7.AlgebraicCentralMoment
