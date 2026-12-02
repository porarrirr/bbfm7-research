import Swarm.Contributions.BBFM7LiteralUniformClassification
import Mathlib.Algebra.Polynomial.Derivative

/-!
Exact coefficient moments for the positive classification in #264.
In particular, removing three pure masks is a deterministic inequality
on the actual positive residual polynomial, without introducing a
conditional label distribution or an assumed moment identity.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.AlgebraicCentralMoment
open Swarm.BBFM7.LiteralUniformClassification

noncomputable section

def momentOne (P : ℝ[X]) : ℝ := mass (derivative P)
def momentTwo (P : ℝ[X]) : ℝ := mass (derivative (derivative P)) + momentOne P
def squareMoment (P : ℝ[X]) (x : ℝ) : ℝ :=
  momentTwo P - 2*x*momentOne P + x^2*mass P

lemma first_add (P Q : ℝ[X]) : momentOne (P+Q) = momentOne P + momentOne Q := by
  simp [momentOne, derivative_add]

lemma second_add (P Q : ℝ[X]) : momentTwo (P+Q) = momentTwo P + momentTwo Q := by
  simp only [momentTwo, first_add, map_add]
  ring

lemma square_add (P Q : ℝ[X]) (x : ℝ) :
    squareMoment (P+Q) x = squareMoment P x + squareMoment Q x := by
  simp only [squareMoment, second_add, first_add, map_add]
  ring

lemma mass_monomial' (n : ℕ) (a : ℝ) : mass (monomial n a) = a := by
  simp [mass, Polynomial.eval₂_monomial]

lemma first_monomial (n : ℕ) (a : ℝ) : momentOne (monomial n a) = a*n := by
  rw [momentOne, derivative_monomial, mass_monomial']

lemma second_monomial (n : ℕ) (a : ℝ) : momentTwo (monomial n a) = a*(n:ℝ)^2 := by
  rw [momentTwo, derivative_monomial, derivative_monomial, mass_monomial', first_monomial]
  cases n with
  | zero => simp
  | succ n =>
    simp [Nat.cast_succ]
    ring

lemma square_monomial (n : ℕ) (a x : ℝ) :
    squareMoment (monomial n a) x = a*((n:ℝ)-x)^2 := by
  rw [squareMoment, second_monomial, first_monomial, mass_monomial']
  ring

lemma square_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    squareMoment (∑ i ∈ s, f i) x = ∑ i ∈ s, squareMoment (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [squareMoment, momentTwo, momentOne]
  | @insert a s ha ih =>
    rw [sum_insert ha, square_add, ih, sum_insert ha]

lemma first_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    momentOne (∑ i ∈ s, f i) = ∑ i ∈ s, momentOne (f i) := by
  simp [momentOne, map_sum]

/-- The formal derivative expression is the literal full coefficient
second moment, with no truncation or support assumption. -/
theorem square_coeff (P : ℝ[X]) (x : ℝ) :
    squareMoment P x = ∑ n ∈ P.support, P.coeff n*((n:ℝ)-x)^2 := by
  conv_lhs => rw [← P.sum_monomial_eq, Polynomial.sum_def]
  rw [square_sum]
  apply sum_congr rfl
  intro i _
  exact square_monomial i _ x

theorem first_coeff (P : ℝ[X]) :
    momentOne P = ∑ n ∈ P.support, P.coeff n*(n:ℝ) := by
  conv_lhs => rw [← P.sum_monomial_eq, Polynomial.sum_def]
  rw [first_sum]
  apply sum_congr rfl
  intro i _
  exact first_monomial i _

theorem square_nonneg {P : ℝ[X]} (hP : Nonneg P) (x : ℝ) :
    0 ≤ squareMoment P x := by
  rw [square_coeff]
  exact sum_nonneg (fun i _ => mul_nonneg (hP i) (sq_nonneg _))

theorem mass_nonneg' {P : ℝ[X]} (hP : Nonneg P) : 0 ≤ mass P := by
  change 0 ≤ P.eval₂ (RingHom.id ℝ) 1
  rw [eval₂_eq_sum, Polynomial.sum_def]
  exact sum_nonneg (fun i _ => by simpa using hP i)

lemma first_mul (P Q : ℝ[X]) :
    momentOne (P*Q) = momentOne P*mass Q + mass P*momentOne Q := by
  simp only [momentOne, derivative_mul, map_add, map_mul]

lemma second_mul (P Q : ℝ[X]) :
    momentTwo (P*Q) = momentTwo P*mass Q + 2*momentOne P*momentOne Q + mass P*momentTwo Q := by
  simp only [momentTwo, momentOne, derivative_mul, map_add, map_mul]
  ring

/-- Exact centered product law for arbitrary real coefficient polynomials. -/
theorem square_mul (P Q : ℝ[X]) (x y : ℝ) :
    squareMoment (P*Q) (x+y) =
      squareMoment P x * mass Q + mass P * squareMoment Q y +
      2*(momentOne P-x*mass P)*(momentOne Q-y*mass Q) := by
  simp only [squareMoment, first_mul, second_mul, map_mul]
  ring

/-- A centered mass-one factor can be removed from a positive product.
This is the actual conditional Jensen step, including zero residual mass. -/
theorem remove_centered (U G B : ℝ[X]) (c x : ℝ)
    (hU : Nonneg U) (hG : Nonneg G) (hB : Nonneg B)
    (hm : mass U = 1) (hc : momentOne U = c) :
    squareMoment G (x-c) ≤ squareMoment (U*G+B) x := by
  have he := square_mul U G c (x-c)
  rw [show c+(x-c)=x by ring, hm, hc] at he
  have hs := mul_nonneg (square_nonneg hU c) (mass_nonneg' hG)
  have hb := square_nonneg hB x
  rw [square_add, he]
  nlinarith only [hs, hb]

lemma first_weighted (n : ℕ) (f : ℕ → ℝ) :
    momentOne (weighted n f) = ∑ i ∈ range n, f i*(i:ℝ) := by
  rw [weighted, first_sum]
  apply sum_congr rfl
  intro i _
  rw [C_mul_X_pow_eq_monomial, first_monomial]

lemma sum_indices (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem pure_mean (W : ℕ) (hW : 0 < W) :
    momentOne (Swarm.BBFM7.LiteralUniformClassification.pure W) = ((W:ℝ)-1)/2 := by
  have hw : (W:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hW)
  rw [Swarm.BBFM7.LiteralUniformClassification.pure, first_weighted, ← mul_sum, sum_indices]
  field_simp [hw]

lemma pure_cube_mean (W : ℕ) (hW : 0 < W) :
    momentOne (Swarm.BBFM7.LiteralUniformClassification.pure W^3) = 3*((W:ℝ)-1)/2 := by
  rw [show (3:ℕ)=2+1 by norm_num, pow_succ, pow_two, first_mul, first_mul]
  simp only [map_mul, mass_pure W hW, pure_mean W hW]
  ring

/-- The exact classification of the literal fine path now also controls
the actual residual coefficient moment, for every real center x.
No premise about conditional labels or their independence is needed. -/
theorem literal_classification_moment (z p : ℝ) (s l : ℕ → ℕ) (n : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hp : p = 3/8 ∨ p = 9/10) (hpy : p ≤ z^(2^n))
    (hs : ∀ i < n, 131 ≤ s i) :
    ∃ G B : ℝ[X], Nonneg G ∧ Nonneg B ∧
      fine (C z*X) s l n = Swarm.BBFM7.LiteralUniformClassification.pure (2^n)^3 * G + tilt (2^n) z^3 * B ∧
      mass (tilt (2^n) z^3 * B) ≤
        (1/(10:ℝ)^20) * mass (fine (C z*X) s l n) ∧
      ∀ x : ℝ, squareMoment G (x-3*((2^n:ℕ):ℝ)/2+3/2) ≤
        squareMoment (fine (C z*X) s l n) x := by
  obtain ⟨G,B,hG,hB,he,hbad⟩ := literal_fine_classification z p s l n hz hz1 hp hpy hs
  have hW : 0 < (2:ℕ)^n := by positivity
  have hU : Nonneg (Swarm.BBFM7.LiteralUniformClassification.pure (2^n)) := nn_weighted _ _ (fun _ _ => by positivity)
  have hD : Nonneg (tilt (2^n) z) := by
    apply nn_weighted
    intro j _
    exact div_nonneg (pow_nonneg hz.le _) (norm_bounds _ _ hW hz hz1).1.le
  refine ⟨G,B,hG,hB,he,hbad,?_⟩
  intro x
  have hh := remove_centered (Swarm.BBFM7.LiteralUniformClassification.pure (2^n)^3) G (tilt (2^n) z^3 * B)
    (3*((((2^n : ℕ) : ℝ))-1)/2) x (nn_pow hU 3) hG
    (nn_mul (nn_pow hD 3) hB)
    (by rw [map_pow, mass_pure (2^n) hW, one_pow])
    (pure_cube_mean (2^n) hW)
  rw [← he] at hh
  have harg : x - 3 * ((2 ^ n : ℕ) : ℝ) / 2 + 3 / 2 = x - 3 * (((2 ^ n : ℕ) : ℝ) - 1) / 2 := by ring
  rw [harg]
  exact hh

/-- Actual path exponents with the allowed root deletions, not arbitrary
independent lag coordinates. The same residual pays every center x. -/
theorem sufficient_source_moment (z p : ℝ) (m j : ℕ → ℕ) (n q : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hp : p = 3/8 ∨ p = 9/10)
    (hpy : p ≤ z^(2^n)) (hq : q ≤ 2)
    (hs : ∀ i < n, 512 ≤ m i ∧ j i ≤ m i ∧ m i-j i ≤ m i/2) :
    ∃ G B : ℝ[X], Nonneg G ∧ Nonneg B ∧
      fine (C z*X) (fun i => 2*j i - if i=0 then q else 0) (fun i => m i-j i) n =
        Swarm.BBFM7.LiteralUniformClassification.pure (2^n)^3*G + tilt (2^n) z^3*B ∧
      mass (tilt (2^n) z^3*B) ≤ (1/(10:ℝ)^20) *
        mass (fine (C z*X) (fun i => 2*j i - if i=0 then q else 0) (fun i => m i-j i) n) ∧
      ∀ x : ℝ, squareMoment G (x-3*((2^n:ℕ):ℝ)/2+3/2) ≤
        squareMoment
          (fine (C z*X) (fun i => 2*j i - if i=0 then q else 0) (fun i => m i-j i) n) x := by
  apply literal_classification_moment z p _ _ n hz hz1 hp hpy
  intro i hi
  obtain ⟨hm,hj,hl⟩ := hs i hi
  split_ifs <;> omega

end

#print axioms square_coeff
#print axioms square_mul
#print axioms sufficient_source_moment
end Swarm.BBFM7.AlgebraicCentralMoment
