import Swarm.Contributions.BBFM7CentralPathLaw
import BBFM.Binary.Unimodality.PackedBinary

/-!
# Exact homogeneous normalizers for the concrete central replay

The packed evaluator uses integer homogeneous masses, not an external
normalization table. This module identifies the scalar recurrence and its
two normalized mixture weights with the protected numerator recurrence at
every row, for arbitrary nonnegative rational tilts.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.CentralPathLaw
open scoped BigOperators

namespace Swarm.BBFM7.CentralHomogeneousMass

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def rowDegree (m : ℕ) : ℕ := 2*center (2*m)
def carryLength (m : ℕ) : ℕ := padicValNat 2 (m+1)+1
def carryDegree (t : ℕ) : ℕ := ∑ i ∈ Finset.range t, 2^(i+1)

def carryMass (t n q : ℕ) : ℕ :=
  ∏ i ∈ Finset.range t, (n^(2^(i+1):ℕ)+q^(2^(i+1):ℕ))

lemma degree_step (m : ℕ) :
    rowDegree (m+1) = rowDegree m+carryDegree (carryLength m) := by
  have h := center_step m
  unfold jumpLength at h
  have hs := sum_binary_degrees (padicValNat 2 (m+1)+1)
  unfold rowDegree carryDegree carryLength
  rw [show 2*(m+1)=2*m+2 by omega]
  omega

lemma center_even_part (m : ℕ) : center m = center (2*(m/2)) := by
  rcases Nat.even_or_odd' m with ⟨t, ht | ht⟩
  · have he : 2*(m/2) = m := by omega
    rw [he]
  · have he : 2*(m/2) = 2*t := by omega
    rw [ht, center_odd]
    have hd : (2*t+1)/2 = t := by omega
    rw [hd]

lemma degree_child (m : ℕ) :
    rowDegree (m+1) = 2*(m+1)+2*rowDegree ((m+1)/2) := by
  unfold rowDegree
  rw [center_double (m+1), center_even_part (m+1)]
  ring

lemma ratio_sq (n q : ℕ) :
    ((n*n : ℕ):ℝ)/((q*q : ℕ):ℝ) = ((n:ℝ)/(q:ℝ))^2 := by
  push_cast
  rw [pow_two, div_mul_div_comm]

lemma sum_factor (n q : ℕ) (hq : 0 < q) :
    ((n+q : ℕ):ℝ) = (q:ℝ)*(1+(n:ℝ)/(q:ℝ)) := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hq']
  ring

theorem carryMass_eq (t n q : ℕ) (hq : 0 < q) :
    (carryMass t n q : ℝ) =
      (q:ℝ)^carryDegree t *
        ∏ i ∈ Finset.range t, (1+((n:ℝ)/(q:ℝ))^(2^(i+1):ℕ)) := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  induction t with
  | zero => simp [carryMass, carryDegree]
  | succ t ih =>
    have hc : carryMass (t+1) n q =
        carryMass t n q*(n^(2^(t+1):ℕ)+q^(2^(t+1):ℕ)) := by
      simp [carryMass, Finset.prod_range_succ]
    have hd : carryDegree (t+1) = carryDegree t+2^(t+1) := by
      simp [carryDegree, Finset.sum_range_succ]
    rw [hc, Nat.cast_mul, ih, hd, pow_add, Finset.prod_range_succ]
    have he : ((n^(2^(t+1):ℕ)+q^(2^(t+1):ℕ):ℕ):ℝ) =
        (q:ℝ)^(2^(t+1):ℕ)*(1+((n:ℝ)/(q:ℝ))^(2^(t+1):ℕ)) := by
      push_cast
      rw [div_pow]
      field_simp [pow_ne_zero _ hq']
      ring
    have hexp : 2^(t+1)=2^t*2^1 := by ring
    rw [hexp] at he
    rw [he]
    ring

lemma jump_mass (m : ℕ) (z : ℝ) :
    mass z (jump m) =
      ∏ i ∈ Finset.range (carryLength m), (1+z^(2^(i+1):ℕ)) := by
  rw [jump_carry_product, map_prod]
  unfold carryLength
  apply Finset.prod_congr rfl
  intro i _
  simp only [map_add, map_one, map_pow, mass_X]

theorem carryMass_jump (m n q : ℕ) (hq : 0 < q) :
    (carryMass (carryLength m) n q : ℝ) =
      (q:ℝ)^carryDegree (carryLength m) *
        mass ((n:ℝ)/(q:ℝ)) (jump m) := by
  rw [carryMass_eq _ _ _ hq, jump_mass]

lemma source_mass_pos (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < mass z (numB (2*m)) := by
  have h := mass_prefix_positive m m le_rfl z hz
  simpa [prefixNumerator, tailFactor_self] using h

lemma jump_mass_pos (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 < mass z (jump m) := by
  rw [jump_mass]
  exact Finset.prod_pos (fun _ _ => by positivity)

lemma one_X_mass (z : ℝ) :
    mass z (1+X : ℤ[X]) = 1+z := by
  simp only [map_add, map_one, mass_X]

/-- Actual two-summand source recurrence evaluated at the rational tilt. -/
theorem actual_mass_step (m : ℕ) (z : ℝ) :
    mass z (numB (2*(m+1))) =
      mass z (jump m)*mass z (numB (2*m))+
        (1+z)^(2*(m+1))*mass (z^2) (numB (2*((m+1)/2))) := by
  rw [show 2*(m+1)=2*m+2 by omega, numB_even_recurrence]
  simp only [map_add, map_mul, map_pow, map_one, mass_X, mass_comp_square,
    BinaryCertificate.numB_reduce_half (m+1), show 2*m+2=2*(m+1) by omega]

noncomputable def homMass (m n q : ℕ) : ℝ :=
  (q:ℝ)^rowDegree m*mass ((n:ℝ)/(q:ℝ)) (numB (2*m))

/-- Exact alignment of the two homogeneous degree exponents. -/
theorem homMass_step (m n q : ℕ) (hq : 0 < q) :
    homMass (m+1) n q =
      (carryMass (carryLength m) n q : ℝ)*homMass m n q+
        ((n+q:ℕ):ℝ)^(2*(m+1))*homMass ((m+1)/2) (n*n) (q*q) := by
  unfold homMass
  rw [actual_mass_step, mul_add]
  congr 1
  · rw [carryMass_jump _ _ _ hq, degree_step, pow_add]
    ring
  · have hpow : (((q*q:ℕ):ℝ)^rowDegree ((m+1)/2)) =
        (q:ℝ)^(2*rowDegree ((m+1)/2)) := by
      push_cast
      rw [← pow_two, ← pow_mul]
    rw [degree_child, pow_add, ratio_sq, hpow, sum_factor _ _ hq, mul_pow]
    ring

/-- Computable natural recurrence, using the same integer operations as
the packed engine's scalar row entries. -/
def homEven : (m n q : ℕ) → ℕ
  | 0, _, _ => 1
  | m+1, n, q =>
      carryMass (carryLength m) n q*homEven m n q+
        (n+q)^(2*(m+1))*homEven ((m+1)/2) (n*n) (q*q)
termination_by m _ _ => m
decreasing_by all_goals omega

theorem homEven_eq (m n q : ℕ) (hq : 0 < q) :
    (homEven m n q : ℝ) = homMass m n q := by
  induction m using Nat.strong_induction_on generalizing n q with
  | h m ih =>
    cases m with
    | zero =>
      simp [homEven, homMass, rowDegree, center, numB_zero]
    | succ m =>
      have h1 := ih m (by omega) n q hq
      have h2 := ih ((m+1)/2) (by omega) (n*n) (q*q) (by positivity)
      simp only [homEven, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, h1, h2]
      simpa only [Nat.cast_add] using (homMass_step m n q hq).symm

theorem homEven_pos (m n q : ℕ) (hq : 0 < q) :
    0 < homEven m n q := by
  have h : 0 < (homEven m n q : ℝ) := by
    rw [homEven_eq _ _ _ hq]
    unfold homMass
    exact mul_pos (by positivity) (source_mass_pos m _ (by positivity))
  exact_mod_cast h

def leftMass (m n q : ℕ) : ℕ :=
  carryMass (carryLength m) n q*homEven m n q

def rightMass (m n q : ℕ) : ℕ :=
  (n+q)^(2*(m+1))*homEven ((m+1)/2) (n*n) (q*q)

lemma homogeneous_sum (m n q : ℕ) :
    homEven (m+1) n q = leftMass m n q+rightMass m n q := by
  simp only [homEven, leftMass, rightMass]

noncomputable def leftPoly (m : ℕ) : ℤ[X] :=
  jump m*numB (2*m)

noncomputable def rightPoly (m : ℕ) : ℤ[X] :=
  (1+X)^(2*(m+1))*(numB (m+1)).comp (X^2)

lemma source_split (m : ℕ) :
    numB (2*(m+1)) = leftPoly m+rightPoly m := by
  unfold leftPoly rightPoly
  simpa only [show 2*(m+1)=2*m+2 by omega] using numB_even_recurrence m

theorem leftMass_scaled (m n q : ℕ) (hq : 0 < q) :
    (leftMass m n q : ℝ) =
      (q:ℝ)^rowDegree (m+1)*mass ((n:ℝ)/(q:ℝ)) (leftPoly m) := by
  unfold leftMass leftPoly
  rw [Nat.cast_mul, homEven_eq _ _ _ hq, carryMass_jump _ _ _ hq]
  unfold homMass
  rw [degree_step, pow_add, map_mul]
  ring

theorem rightMass_scaled (m n q : ℕ) (hq : 0 < q) :
    (rightMass m n q : ℝ) =
      (q:ℝ)^rowDegree (m+1)*mass ((n:ℝ)/(q:ℝ)) (rightPoly m) := by
  unfold rightMass rightPoly
  rw [Nat.cast_mul, Nat.cast_pow, homEven_eq _ _ _ (by positivity : 0 < q*q)]
  unfold homMass
  rw [map_mul, map_pow, one_X_mass, mass_comp_square,
    BinaryCertificate.numB_reduce_half (m+1), ratio_sq]
  have hp : (((q*q:ℕ):ℝ)^rowDegree ((m+1)/2)) =
      (q:ℝ)^(2*rowDegree ((m+1)/2)) := by
    push_cast
    rw [← pow_two, ← pow_mul]
  rw [hp, sum_factor _ _ hq, mul_pow, degree_child, pow_add]
  ring

/-- The integer ratio used to round the left mixture weight is precisely
the mass ratio of the literal left summand. -/
theorem left_weight (m n q : ℕ) (hq : 0 < q) :
    (leftMass m n q : ℝ)/(homEven (m+1) n q : ℝ) =
      mass ((n:ℝ)/(q:ℝ)) (leftPoly m) /
        mass ((n:ℝ)/(q:ℝ)) (numB (2*(m+1))) := by
  rw [leftMass_scaled _ _ _ hq, homEven_eq _ _ _ hq]
  unfold homMass
  have hq' : (q:ℝ)^rowDegree (m+1) ≠ 0 := by positivity
  have hmass := (source_mass_pos (m+1) ((n:ℝ)/(q:ℝ)) (by positivity)).ne'
  field_simp [hq',hmass]

theorem right_weight (m n q : ℕ) (hq : 0 < q) :
    (rightMass m n q : ℝ)/(homEven (m+1) n q : ℝ) =
      mass ((n:ℝ)/(q:ℝ)) (rightPoly m) /
        mass ((n:ℝ)/(q:ℝ)) (numB (2*(m+1))) := by
  rw [rightMass_scaled _ _ _ hq, homEven_eq _ _ _ hq]
  unfold homMass
  have hq' : (q:ℝ)^rowDegree (m+1) ≠ 0 := by positivity
  have hmass := (source_mass_pos (m+1) ((n:ℝ)/(q:ℝ)) (by positivity)).ne'
  field_simp [hq',hmass]

/-- Normalization of the actual tilted polynomial, not a substitute law. -/
noncomputable def normAt (P : ℤ[X]) (z : ℝ) : ℝ[X] :=
  C (1/mass z P)*tiltedPoly P z

lemma normAt_mul (P Q : ℤ[X]) (z : ℝ)
    (hp : 0 < mass z P) (hq : 0 < mass z Q) :
    normAt (P*Q) z = normAt P z*normAt Q z := by
  unfold normAt
  rw [map_mul, tiltedPoly_mul]
  have he : (1/(mass z P*mass z Q):ℝ) =
      (1/mass z P)*(1/mass z Q) := by field_simp [hp.ne',hq.ne']
  rw [he, C_mul]
  ring

lemma normAt_pow (P : ℤ[X]) (z : ℝ) (hP : 0 < mass z P) (k : ℕ) :
    normAt (P^k) z = normAt P z^k := by
  induction k with
  | zero => simp [normAt, tiltedPoly]
  | succ k ih =>
    have hp : 0 < mass z (P^k) := by rw [map_pow]; positivity
    rw [pow_succ, normAt_mul _ _ _ hp hP, ih, pow_succ]

lemma normAt_comp_square (P : ℤ[X]) (z : ℝ) :
    normAt (P.comp (X^2)) z = (normAt P (z^2)).comp (X^2) := by
  unfold normAt
  rw [mass_comp_square, tiltedPoly_comp_X_sq, Polynomial.mul_comp, Polynomial.C_comp]

lemma normAt_add (P Q : ℤ[X]) (z : ℝ)
    (hp : 0 < mass z P) (hq : 0 < mass z Q) :
    normAt (P+Q) z =
      C (mass z P/(mass z P+mass z Q))*normAt P z+
        C (mass z Q/(mass z P+mass z Q))*normAt Q z := by
  unfold normAt
  rw [map_add, tiltedPoly_add, mul_add]
  have hs := (add_pos hp hq).ne'
  have h1 : mass z P/(mass z P+mass z Q)*(1/mass z P) =
      1/(mass z P+mass z Q) := by field_simp [hp.ne',hs]
  have h2 : mass z Q/(mass z P+mass z Q)*(1/mass z Q) =
      1/(mass z P+mass z Q) := by field_simp [hq.ne',hs]
  rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, h1,h2]

/-- Complete literal normalized row recurrence used by #372, before any
fixed-point floor. Both exact weights are the computable homogeneous
integer ratios, and the child has the doubled stride/tilt. -/
theorem normalized_source_step (m n q : ℕ) (hq : 0 < q) :
    let z : ℝ := (n:ℝ)/(q:ℝ)
    normAt (numB (2*(m+1))) z =
      C ((leftMass m n q : ℝ)/(homEven (m+1) n q : ℝ)) *
        (normAt (jump m) z*normAt (numB (2*m)) z) +
      C ((rightMass m n q : ℝ)/(homEven (m+1) n q : ℝ)) *
        ((normAt (1+X : ℤ[X]) z)^(2*(m+1)) *
          (normAt (numB (2*((m+1)/2))) (z^2)).comp (X^2)) := by
  intro z
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hj := jump_mass_pos m z hz
  have hp := source_mass_pos m z hz
  have hb : 0 < mass z (1+X : ℤ[X]) := by rw [one_X_mass]; linarith
  have hc : 0 < mass (z^2) (numB (m+1)) := by
    rw [BinaryCertificate.numB_reduce_half (m+1)]
    exact source_mass_pos _ _ (sq_nonneg z)
  have hL : 0 < mass z (leftPoly m) := by
    unfold leftPoly
    rw [map_mul]
    positivity
  have hR : 0 < mass z (rightPoly m) := by
    unfold rightPoly
    rw [map_mul, map_pow, mass_comp_square]
    positivity
  have hs : mass z (leftPoly m)+mass z (rightPoly m) =
      mass z (numB (2*(m+1))) := by
    rw [← map_add, ← source_split]
  have hwL := left_weight m n q hq
  have hwR := right_weight m n q hq
  calc
    _ = normAt (leftPoly m+rightPoly m) z := by rw [← source_split]
    _ = C (mass z (leftPoly m)/(mass z (leftPoly m)+mass z (rightPoly m)))*
        normAt (leftPoly m) z +
        C (mass z (rightPoly m)/(mass z (leftPoly m)+mass z (rightPoly m)))*
        normAt (rightPoly m) z := normAt_add _ _ _ hL hR
    _ = _ := by
      rw [hs, ← hwL, ← hwR]
      unfold leftPoly rightPoly
      rw [normAt_mul _ _ _ hj hp,
        normAt_mul _ _ _ (by rw [map_pow]; positivity)
          (by rw [mass_comp_square]; exact hc),
        normAt_pow _ _ hb, normAt_comp_square,
        BinaryCertificate.numB_reduce_half (m+1)]

/-- The literal prefix is updated by the same normalized carry factor;
no separate prefix normalizer or coefficient array is needed. -/
theorem normalized_prefix_step (m a : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) :
    normAt (prefixNumerator (m+1) a) z =
      normAt (jump m) z*normAt (prefixNumerator m a) z := by
  rw [prefixNumerator_top_step m a ha]
  exact normAt_mul _ _ _ (jump_mass_pos m z hz)
    (mass_prefix_positive m a ha z hz)

end Swarm.BBFM7.CentralHomogeneousMass

#print axioms Swarm.BBFM7.CentralHomogeneousMass.homEven_eq
#print axioms Swarm.BBFM7.CentralHomogeneousMass.normalized_source_step
#print axioms Swarm.BBFM7.CentralHomogeneousMass.normalized_prefix_step
