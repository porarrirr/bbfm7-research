import Swarm.Contributions.BBFM7CentralPackedReplay
import Swarm.Contributions.BBFM7CentralUnconditionalCurvature
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Packed lower probability polynomials

A semantic lower-polynomial invariant for the actual packed subprobability
algorithm of #363. Carry-free convolution is proved using the protected
packed polynomial uniqueness theorem; the bitwise floor is then proved
to preserve the lower bound. The executable operations contain only
Nat arithmetic, not polynomial coefficient traversals.
-/

open Polynomial Finset BinaryResearch BinaryCertificate
open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPathLaw
open scoped BigOperators

namespace Swarm.BBFM7.CentralPackedSemantics

abbrev scale : ℕ := 2^80
abbrev width : ℕ := 161
abbrev base : ℕ := 2^width

noncomputable def unpack (x : ℕ) : ℤ[X] := listPoly (Nat.digits base x)

theorem unpack_eval (x : ℕ) : (unpack x).eval (base : ℤ) = (x : ℤ) := by
  rw [unpack, listPoly_eval, Nat.ofDigits_digits]

theorem unpack_coeff (x k : ℕ) :
    (unpack x).coeff k = (digit width x k : ℤ) := by
  rw [unpack, listPoly_coeff, digit,
    ← Nat.getD_digits x k (b := base) (by norm_num [base, width]),
    List.getD_eq_getElem?_getD]

theorem unpack_nonneg (x k : ℕ) : 0 ≤ (unpack x).coeff k := by
  rw [unpack_coeff]
  positivity

lemma unpack_mass_nn (x : ℕ) : 0 ≤ (unpack x).eval 1 := by
  rw [unpack]
  rw [show (1:ℤ) = ((1:ℕ):ℤ) by norm_num, listPoly_eval]
  positivity

/-- Carry-free equality can be established without extracting any digits. -/
theorem unpack_eq (P : ℤ[X]) (x : ℕ)
    (hnn : ∀ k, 0 ≤ P.coeff k)
    (hm : P.eval 1 < (base : ℤ)) (hev : P.eval (base : ℤ) = (x : ℤ)) :
    unpack x = P := by
  unfold unpack
  apply polynomial_eq_of_packed P P.natDegree base (Nat.digits base x)
  · intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hk
  · exact hnn
  · exact hm
  · intro a ha
    exact Nat.digits_lt_base (by norm_num [base, width]) ha
  · rw [Nat.ofDigits_digits, ← hev]

/-- The product is an exact coefficient convolution, not a carried base
expansion: total masses at most 2^80 imply product mass at most 2^160. -/
theorem unpack_mul (x y : ℕ) (hx : (unpack x).eval 1 ≤ (scale : ℤ))
    (hy : (unpack y).eval 1 ≤ (scale : ℤ)) :
    unpack (x*y) = unpack x * unpack y := by
  apply unpack_eq
  · exact coeff_mul_nonneg _ _ (unpack_nonneg x) (unpack_nonneg y)
  · rw [Polynomial.eval_mul]
    have h := mul_le_mul hx hy (unpack_mass_nn y)
      (show 0 ≤ (scale : ℤ) by positivity)
    exact h.trans_lt (by norm_num [scale, base, width])
  · rw [Polynomial.eval_mul, unpack_eval, unpack_eval, Nat.cast_mul]

theorem unpack_add (x y : ℕ) (hx : (unpack x).eval 1 ≤ (scale : ℤ))
    (hy : (unpack y).eval 1 ≤ (scale : ℤ)) :
    unpack (x+y) = unpack x + unpack y := by
  apply unpack_eq
  · intro k
    rw [Polynomial.coeff_add]
    exact add_nonneg (unpack_nonneg x k) (unpack_nonneg y k)
  · rw [Polynomial.eval_add]
    exact (add_le_add hx hy).trans_lt (by norm_num [scale, base, width])
  · rw [Polynomial.eval_add, unpack_eval, unpack_eval, Nat.cast_add]

lemma unpack_const (x : ℕ) (hx : x < base) : unpack x = C (x : ℤ) := by
  apply unpack_eq
  · intro k
    rw [Polynomial.coeff_C]
    split_ifs <;> positivity
  · simpa using (show (x : ℤ) < (base : ℤ) by exact_mod_cast hx)
  · simp

lemma unpack_out (x n k : ℕ) (hx : x < base^n) (hk : n ≤ k) :
    (unpack x).coeff k = 0 := by
  rw [unpack_coeff, digit]
  have hpow : base^n ≤ base^k :=
    Nat.pow_le_pow_right (by norm_num [base, width]) hk
  change ((x / base^k % base : ℕ) : ℤ) = 0
  rw [Nat.div_eq_of_lt (hx.trans_le hpow)]
  simp

/-- The mask confines every rounded product to its declared digit window. -/
lemma floor_bound (x n : ℕ) : floorPacked width 80 n x < base^n := by
  have hmask : repeatDigits base (2^(width-80)-1) n < base^n := by
    rw [repeatDigits_eq _ _ _ (by norm_num [base, width])]
    have hd : ∀ d ∈ List.replicate n (2^(width-80)-1), d < base := by
      intro d hd
      have he := List.eq_of_mem_replicate hd
      rw [he]
      norm_num [base, width]
    have h := Nat.ofDigits_lt_base_pow_length (by norm_num [base, width]) hd
    simpa using h
  unfold floorPacked
  exact Nat.and_le_right.trans_lt hmask

/-- All coefficient floors are simultaneous; no assumption on the
arithmetic error of a machine operation is used. -/
theorem floor_coeff_le (x n k : ℕ) :
    ((unpack (floorPacked width 80 n x)).coeff k : ℝ) ≤
      ((unpack x).coeff k : ℝ)/(scale : ℝ) := by
  by_cases hk : k < n
  · rw [unpack_coeff, unpack_coeff,
      floorPacked_digit width 80 n x k (by decide) (by decide) hk]
    push_cast
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^80)).2
    have hi := Int.ediv_mul_le (digit width x k : ℤ) (b := (2^80:ℤ)) (by positivity)
    exact_mod_cast hi
  · rw [unpack_out _ n k (floor_bound x n) (by omega)]
    push_cast
    exact div_nonneg (by exact_mod_cast unpack_nonneg x k) (by positivity)

/-- Lower fixed-point polynomial invariant; every integer digit divided
by the fixed scale lies below the corresponding exact coefficient. -/
def Lower (x : ℕ) (P : ℝ[X]) : Prop :=
  ∀ k : ℕ, ((unpack x).coeff k : ℝ) ≤ (scale : ℝ)*P.coeff k

theorem lower_nonneg (x : ℕ) (P : ℝ[X]) (h : Lower x P) (k : ℕ) :
    0 ≤ P.coeff k := by
  have hx : 0 ≤ ((unpack x).coeff k : ℝ) := by
    exact_mod_cast unpack_nonneg x k
  have hp := hx.trans (h k)
  by_contra! hn
  have ht := mul_neg_of_pos_of_neg (show 0 < (scale : ℝ) by positivity) hn
  linarith

/-- The mass bound needed for the next carry-free packed multiplication
is a consequence of coefficient lower bounds and exact probability mass. -/
theorem lower_mass (x : ℕ) (P : ℝ[X]) (h : Lower x P)
    (hm : polyMass P ≤ 1) : (unpack x).eval 1 ≤ (scale : ℤ) := by
  have hsub : (unpack x).support ⊆ P.support := by
    intro k hk
    by_contra hnot
    have h0 := h k
    rw [Polynomial.notMem_support_iff.mp hnot, mul_zero] at h0
    have hpos : 0 < (unpack x).coeff k :=
      lt_of_le_of_ne (unpack_nonneg x k)
        (Ne.symm (Polynomial.mem_support_iff.mp hk))
    have hposR : 0 < ((unpack x).coeff k : ℝ) := by exact_mod_cast hpos
    linarith
  have hsum :
      (∑ k ∈ (unpack x).support, ((unpack x).coeff k : ℝ)) ≤
        ∑ k ∈ P.support, (scale : ℝ)*P.coeff k := by
    calc
      _ ≤ ∑ k ∈ (unpack x).support, (scale : ℝ)*P.coeff k :=
        Finset.sum_le_sum fun k _ => h k
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => mul_nonneg (by positivity) (lower_nonneg x P h k))
  have hL : ((Polynomial.eval (1:ℤ) (unpack x) : ℤ) : ℝ) =
      ∑ k ∈ (unpack x).support, ((unpack x).coeff k : ℝ) := by
    have hh : ((Polynomial.eval (1:ℤ) (unpack x) : ℤ) : ℝ) =
        Polynomial.eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) 1) (unpack x) :=
      (Polynomial.eval₂_hom (p := unpack x) (Int.castRingHom ℝ) (1:ℤ)).symm
    rw [hh, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    simp
  have hP : (∑ k ∈ P.support, (scale : ℝ)*P.coeff k) =
      (scale : ℝ)*polyMass P := by
    rw [← Finset.mul_sum]
    unfold polyMass
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp
  rw [← hL, hP] at hsum
  have hfin := hsum.trans (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (scale : ℝ) by positivity))
  rw [mul_one] at hfin
  exact (Int.cast_le (R := ℝ)).mp hfin

/-- One multiplication and one bitwise mask implement a valid lower
coefficient convolution of the two exact subprobability polynomials. -/
theorem lower_mul (x y n : ℕ) (P Q : ℝ[X])
    (hx : Lower x P) (hy : Lower y Q)
    (hP : polyMass P ≤ 1) (hQ : polyMass Q ≤ 1) :
    Lower (floorPacked width 80 n (x*y)) (P*Q) := by
  have hxmass := lower_mass x P hx hP
  have hymass := lower_mass y Q hy hQ
  intro k
  have hcoeff : ((unpack x * unpack y).coeff k : ℝ) ≤
      (scale : ℝ)^2*(P*Q).coeff k := by
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ij _
    calc
      _ ≤ ((scale : ℝ)*P.coeff ij.1)*((scale : ℝ)*Q.coeff ij.2) :=
        mul_le_mul (hx ij.1) (hy ij.2)
          (by exact_mod_cast unpack_nonneg y ij.2)
          (mul_nonneg (by positivity) (lower_nonneg x P hx ij.1))
      _ = _ := by ring
  calc
    _ ≤ ((unpack (x*y)).coeff k : ℝ)/(scale : ℝ) := floor_coeff_le _ _ _
    _ = ((unpack x * unpack y).coeff k : ℝ)/(scale : ℝ) := by
      rw [unpack_mul x y hxmass hymass]
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < (scale : ℝ))).2
      rw [show (scale:ℝ)*(P*Q).coeff k*(scale:ℝ) =
        (scale:ℝ)^2*(P*Q).coeff k by ring]
      exact hcoeff

theorem lower_add (x y : ℕ) (P Q : ℝ[X])
    (hx : Lower x P) (hy : Lower y Q)
    (hP : polyMass P ≤ 1) (hQ : polyMass Q ≤ 1) :
    Lower (x+y) (P+Q) := by
  intro k
  rw [unpack_add x y (lower_mass x P hx hP) (lower_mass y Q hy hQ),
    Polynomial.coeff_add, Int.cast_add, Polynomial.coeff_add, mul_add]
  exact add_le_add (hx k) (hy k)

/-- A rounded mixture weight is a constant packed polynomial. -/
theorem lower_constant (w : ℕ) (a : ℝ) (ha : a ≤ 1)
    (hw : (w : ℝ) ≤ (scale : ℝ)*a) :
    Lower w (C a) := by
  have hle : (w : ℝ) ≤ (scale : ℝ) := by
    have h := mul_le_mul_of_nonneg_left ha (show 0 ≤ (scale : ℝ) by positivity)
    linarith
  have hN : w ≤ scale := by exact_mod_cast hle
  have hwbase : w < base := hN.trans_lt (by norm_num [scale, base, width])
  intro k
  rw [unpack_const w hwbase, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs with hk
  · simpa using hw
  · simp

theorem lower_scalar (x w n : ℕ) (P : ℝ[X]) (a : ℝ)
    (hx : Lower x P) (hP : polyMass P ≤ 1) (ha : a ≤ 1)
    (hw : (w : ℝ) ≤ (scale : ℝ)*a) :
    Lower (floorPacked width 80 n (x*w)) (C a*P) := by
  rw [Nat.mul_comm x w]
  exact lower_mul w x n (C a) P (lower_constant w a ha hw) hx
    (by simpa [polyMass] using ha) hP

lemma floor_fraction (n d : ℕ) (hd : 0 < d) :
    ((scale*n/d : ℕ) : ℝ) ≤ (scale : ℝ)*(n : ℝ)/(d : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd)).2
  exact_mod_cast Nat.div_mul_le_self (scale*n) d

/-- Exact normalized addition is the positive mixture of two normalized
summands, with the weights determined by the original masses. -/
noncomputable def normalize (P : ℝ[X]) : ℝ[X] :=
  C (1/polyMass P)*P

lemma normalized_mass (P : ℝ[X]) (hp : 0 < polyMass P) :
    polyMass (normalize P) = 1 := by
  unfold normalize polyMass at *
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  field_simp [ne_of_gt hp]

lemma normalized_mul (P Q : ℝ[X]) (hp : 0 < polyMass P)
    (hq : 0 < polyMass Q) :
    normalize (P*Q) = normalize P * normalize Q := by
  unfold normalize
  rw [polyMass_mul]
  have he : (1 / (polyMass P * polyMass Q) : ℝ) =
      (1 / polyMass P) * (1 / polyMass Q) := by
    field_simp [hp.ne', hq.ne']
  rw [he, C_mul]
  ring

lemma normalized_add (P Q : ℝ[X]) (hp : 0 < polyMass P)
    (hq : 0 < polyMass Q) :
    normalize (P+Q) =
      C (polyMass P/(polyMass P+polyMass Q))*normalize P +
      C (polyMass Q/(polyMass P+polyMass Q))*normalize Q := by
  have hm : polyMass (P+Q) = polyMass P+polyMass Q := by simp [polyMass]
  unfold normalize
  rw [hm, mul_add]
  have hpos : 0 < polyMass P+polyMass Q := add_pos hp hq
  rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
  have h1 : polyMass P/(polyMass P+polyMass Q)*(1/polyMass P) =
      1/(polyMass P+polyMass Q) := by field_simp [hp.ne', hpos.ne']
  have h2 : polyMass Q/(polyMass P+polyMass Q)*(1/polyMass Q) =
      1/(polyMass P+polyMass Q) := by field_simp [hq.ne', hpos.ne']
  rw [h1, h2]

/-- A packed mixture with two rounded weights preserves the exact
normalized law, including both independent coefficient-floor losses. -/
theorem lower_mixture (x y wx wy n : ℕ) (P Q : ℝ[X]) (a b : ℝ)
    (hx : Lower x P) (hy : Lower y Q)
    (hP : polyMass P = 1) (hQ : polyMass Q = 1)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hwx : (wx : ℝ) ≤ (scale : ℝ)*a)
    (hwy : (wy : ℝ) ≤ (scale : ℝ)*b) :
    Lower (floorPacked width 80 n (x*wx) +
      floorPacked width 80 n (y*wy)) (C a*P+C b*Q) := by
  have hx' := lower_scalar x wx n P a hx hP.le ha hwx
  have hy' := lower_scalar y wy n Q b hy hQ.le hb hwy
  apply lower_add _ _ _ _ hx' hy'
  · rw [polyMass_mul, hP, mul_one]
    simpa [polyMass] using ha
  · rw [polyMass_mul, hQ, mul_one]
    simpa [polyMass] using hb

#print axioms unpack_eq
#print axioms unpack_mul
#print axioms floor_coeff_le
#print axioms lower_mul
#print axioms lower_scalar
#print axioms lower_mixture
#print axioms normalized_add

end Swarm.BBFM7.CentralPackedSemantics
