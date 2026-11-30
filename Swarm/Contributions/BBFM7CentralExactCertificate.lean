import BBFM.Binary.Results
import Mathlib.Tactic

/-!
An exact, signed integer checker for the coarse tilted quadratic envelopes of
PR #162. Its acceptance does not depend on mantissa truncation, floating point,
a claimed mode maximum, or division in the checker. The outer two entries
are checked, not assumed. This is a checker soundness candidate, not a proof
that all the central certificates have been replayed in the kernel.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.CentralExactCertificate

def delta (w : ℤ → ℤ) (j : ℤ) : ℤ :=
  2 * w j - w (j - 1) - w (j + 1)

def mass (D : ℕ) (w : ℤ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range (D + 1), w (i : ℤ)

def WeightCheck (D : ℕ) (w : ℤ → ℤ) (S B R2 xi : ℤ) : Prop :=
  0 < S ∧ 0 < B ∧ 0 < mass D w ∧ 0 ≤ xi ∧ xi ≤ (D : ℤ) ∧
    ∀ i ∈ Finset.range (D + 3),
      B * (R2 - ((i : ℤ) - 1 - xi)^2) * mass D w ≤
        S * delta w ((i : ℤ) - 1)

def checkWeights (D : ℕ) (w : ℤ → ℤ) (S B R2 xi : ℤ) : Bool :=
  @decide (WeightCheck D w S B R2 xi)
    (by unfold WeightCheck; infer_instance)

theorem window_of_check {D : ℕ} {w : ℤ → ℤ} {S B R2 xi : ℤ}
    (h : checkWeights D w S B R2 xi = true) :
    WeightCheck D w S B R2 xi := by
  unfold checkWeights at h
  exact of_decide_eq_true h

/-- For a nonnegative finitely supported sequence, checking the two exterior
neighbors suffices for every farther exterior integer. In particular, a
negative second difference is never silently replaced by zero. -/
theorem window_global (D : ℕ) (w : ℤ → ℤ) (S B R2 xi T : ℤ)
    (hS : 0 < S) (hB : 0 < B) (hT : 0 < T)
    (hxi0 : 0 ≤ xi) (hxiD : xi ≤ (D : ℤ))
    (hw : ∀ j, 0 ≤ w j)
    (hz : ∀ j, j < 0 ∨ (D : ℤ) < j → w j = 0)
    (hwin : ∀ j : ℤ, -1 ≤ j → j ≤ (D : ℤ) + 1 →
      B * (R2 - (j - xi)^2) * T ≤ S * delta w j) :
    ∀ j : ℤ, B * (R2 - (j - xi)^2) * T ≤ S * delta w j := by
  intro j
  by_cases hl : j < -1
  · have hleft := hwin (-1) (by omega) (by omega)
    have he : delta w (-1) = -w 0 := by
      unfold delta
      rw [show (-1 : ℤ) - 1 = -2 by norm_num,
        show (-1 : ℤ) + 1 = 0 by norm_num,
        hz (-1) (Or.inl (by omega)), hz (-2) (Or.inl (by omega))]
      all_goals ring
    rw [he] at hleft
    have hneg : B * (R2 - (-1 - xi)^2) * T ≤ 0 :=
      hleft.trans (mul_nonpos_of_nonneg_of_nonpos hS.le (neg_nonpos.mpr (hw 0)))
    have hR : R2 ≤ (-1 - xi)^2 := by
      by_contra! hh
      exact (not_lt_of_ge hneg) (mul_pos (mul_pos hB (sub_pos.mpr hh)) hT)
    have hsq : (-1 - xi)^2 ≤ (j - xi)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ -1-j by omega)
        (show 0 ≤ 2*xi-j+1 by omega)]
    have hzero : delta w j = 0 := by
      unfold delta
      rw [hz j (Or.inl (by omega)), hz (j-1) (Or.inl (by omega)),
        hz (j+1) (Or.inl (by omega))]
      all_goals ring
    rw [hzero, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr (hR.trans hsq))) hT.le
  · by_cases hr : (D : ℤ) + 1 < j
    · have hright := hwin ((D : ℤ)+1) (by omega) (by omega)
      have he : delta w ((D : ℤ)+1) = -w (D : ℤ) := by
        unfold delta
        rw [show (D : ℤ)+1-1 = (D : ℤ) by omega,
          hz ((D : ℤ)+1) (Or.inr (by omega)),
          hz ((D : ℤ)+1+1) (Or.inr (by omega))]
        all_goals ring
      rw [he] at hright
      have hneg : B * (R2 - ((D : ℤ)+1-xi)^2) * T ≤ 0 :=
        hright.trans (mul_nonpos_of_nonneg_of_nonpos hS.le
          (neg_nonpos.mpr (hw (D : ℤ))))
      have hR : R2 ≤ ((D : ℤ)+1-xi)^2 := by
        by_contra! hh
        exact (not_lt_of_ge hneg) (mul_pos (mul_pos hB (sub_pos.mpr hh)) hT)
      have hsq : ((D : ℤ)+1-xi)^2 ≤ (j-xi)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ j-((D : ℤ)+1) by omega)
          (show 0 ≤ j+(D : ℤ)+1-2*xi by omega)]
      have hzero : delta w j = 0 := by
        unfold delta
        rw [hz j (Or.inr (by omega)), hz (j-1) (Or.inr (by omega)),
          hz (j+1) (Or.inr (by omega))]
        all_goals ring
      rw [hzero, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr (hR.trans hsq))) hT.le
    · exact hwin j (by omega) (by omega)

/-- The finite Boolean test implies the exact cross-product at every integer
index, including both zero tails. -/
theorem check_global (D : ℕ) (w : ℤ → ℤ) (S B R2 xi : ℤ)
    (hw : ∀ j, 0 ≤ w j)
    (hz : ∀ j, j < 0 ∨ (D : ℤ) < j → w j = 0)
    (hcheck : checkWeights D w S B R2 xi = true) :
    ∀ j : ℤ, B * (R2 - (j - xi)^2) * mass D w ≤ S * delta w j := by
  obtain ⟨hS, hB, hT, hxi0, hxiD, hwin⟩ := window_of_check hcheck
  apply window_global D w S B R2 xi (mass D w) hS hB hT hxi0 hxiD hw hz
  intro j hj0 hjD
  let i := (j+1).toNat
  have hi : i ∈ Finset.range (D+3) := by
    apply Finset.mem_range.mpr
    dsimp [i]
    omega
  have he : (i : ℤ)-1 = j := by
    dsimp [i]
    omega
  have h := hwin i hi
  have he2 : (i : ℤ)-1-xi = j-xi := by rw [he]
  rw [he2, he] at h
  exact h

noncomputable def normalized (D : ℕ) (w : ℤ → ℤ) (j : ℤ) : ℝ :=
  (w j : ℝ) / (mass D w : ℝ)

/-- Exact normalized second difference. No rounding theorem is needed:
the comparison is a multiplication by two positive integers. -/
theorem check_sound (D : ℕ) (w : ℤ → ℤ) (S B R2 xi : ℤ)
    (hw : ∀ j, 0 ≤ w j)
    (hz : ∀ j, j < 0 ∨ (D : ℤ) < j → w j = 0)
    (hcheck : checkWeights D w S B R2 xi = true) (j : ℤ) :
    (B : ℝ) / (S : ℝ) * ((R2 : ℝ) - ((j : ℝ)-(xi : ℝ))^2) ≤
      2 * normalized D w j - normalized D w (j-1) -
        normalized D w (j+1) := by
  obtain ⟨hS, _, hT, _, _, _⟩ := window_of_check hcheck
  have hI := check_global D w S B R2 xi hw hz hcheck j
  unfold delta at hI
  have hR : (B : ℝ) * ((R2 : ℝ) - ((j : ℝ)-(xi : ℝ))^2) *
      (mass D w : ℝ) ≤
      (S : ℝ) * (2 * (w j : ℝ) - (w (j-1) : ℝ) - (w (j+1) : ℝ)) := by
    exact_mod_cast hI
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have ht : 0 < (mass D w : ℝ) := by exact_mod_cast hT
  have hdiv := div_le_div_of_nonneg_right hR (mul_nonneg hs.le ht.le)
  calc
    _ = ((B : ℝ) * ((R2 : ℝ) - ((j : ℝ)-(xi : ℝ))^2) *
          (mass D w : ℝ)) / ((S : ℝ) * (mass D w : ℝ)) := by
      field_simp [hs.ne', ht.ne']
      all_goals ring
    _ ≤ _ := hdiv
    _ = _ := by
      unfold normalized
      field_simp [hs.ne', ht.ne']
      all_goals ring

/-- Exact rational-tilt integer weights, including their zero extension.
The coefficient function is supplied by the source certificate. -/
def tiltWeight (c : ℕ → ℕ) (D n q : ℕ) (j : ℤ) : ℤ :=
  if 0 ≤ j ∧ j ≤ (D : ℤ) then
    (c j.toNat : ℤ) * (n : ℤ)^j.toNat * (q : ℤ)^(D-j.toNat)
  else 0

theorem tiltWeight_nonneg (c : ℕ → ℕ) (D n q : ℕ) (j : ℤ) :
    0 ≤ tiltWeight c D n q j := by
  unfold tiltWeight
  split <;> positivity

theorem tiltWeight_zero (c : ℕ → ℕ) (D n q : ℕ) (j : ℤ)
    (h : j < 0 ∨ (D : ℤ) < j) : tiltWeight c D n q j = 0 := by
  unfold tiltWeight
  split
  · omega
  · rfl

theorem tiltWeight_at (c : ℕ → ℕ) (D n q j : ℕ)
    (hj : j ≤ D) (hq : 0 < q) :
    (tiltWeight c D n q (j : ℤ) : ℝ) =
      (q : ℝ)^D * ((c j : ℝ) * ((n : ℝ)/(q : ℝ))^j) := by
  have hji : (j : ℤ) ≤ (D : ℤ) := by exact_mod_cast hj
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp : (q : ℝ)^D = (q : ℝ)^j * (q : ℝ)^(D-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  calc
    _ = (c j : ℝ) * (n : ℝ)^j * (q : ℝ)^(D-j) := by
      simp [tiltWeight, hji]
    _ = _ := by
      rw [hp, div_pow]
      field_simp [hqR.ne', pow_ne_zero j hqR.ne']
      all_goals ring

/-- Specialization to actual nonnegative coefficients and rational tilt. -/
theorem tilt_check_sound (c : ℕ → ℕ) (D n q : ℕ) (S B R2 xi : ℤ)
    (h : checkWeights D (tiltWeight c D n q) S B R2 xi = true) (j : ℤ) :
    (B : ℝ) / (S : ℝ) * ((R2 : ℝ) - ((j : ℝ)-(xi : ℝ))^2) ≤
      2 * normalized D (tiltWeight c D n q) j -
      normalized D (tiltWeight c D n q) (j-1) -
      normalized D (tiltWeight c D n q) (j+1) := by
  exact check_sound D _ S B R2 xi (tiltWeight_nonneg c D n q)
    (tiltWeight_zero c D n q) h j

/-- Normalization of one-sided approximate weights loses at most the relative
total mass loss per coordinate, not twice that loss. This also covers the
original mantissa checker if its integer alignment bounds are established. -/
theorem normalization_coordinate (A B w v p q eps : ℝ)
    (hA : 0 < A) (hAB : B ≤ A)
    (hloss : A-B ≤ eps*A) (hwv : 0 ≤ w-v) (hcoord : w-v ≤ A-B)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp : A*p = w) (hq : B*q = v) :
    -eps ≤ p-q ∧ p-q ≤ eps := by
  have hprod0 := mul_nonneg (sub_nonneg.mpr hAB) hq0
  have hprod1 := mul_le_mul_of_nonneg_left hq1 (sub_nonneg.mpr hAB)
  have hid : A*(p-q) = w-v-(A-B)*q := by
    calc
      _ = A*p-B*q-(A-B)*q := by ring
      _ = _ := by rw [hp, hq]
  constructor
  · by_contra! h
    have hm := mul_lt_mul_of_pos_left h hA
    nlinarith only [hm, hid, hloss, hwv, hprod1]
  · by_contra! h
    have hm := mul_lt_mul_of_pos_left h hA
    nlinarith only [hm, hid, hloss, hcoord, hprod0]

/-- The integer weights have exactly the same normalized law as the
ordinary rational tilt; the common denominator is not approximated. -/
theorem mass_tiltWeight (c : ℕ → ℕ) (D n q : ℕ) (hq : 0 < q) :
    (mass D (tiltWeight c D n q) : ℝ) =
      (q : ℝ)^D * ∑ i ∈ Finset.range (D+1),
        (c i : ℝ) * ((n : ℝ)/(q : ℝ))^i := by
  unfold mass
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ D := by
    have hh := Finset.mem_range.mp hi
    omega
  exact tiltWeight_at c D n q i hi' hq

theorem normalized_tiltWeight (c : ℕ → ℕ) (D n q j : ℕ)
    (hq : 0 < q) (hj : j ≤ D) :
    normalized D (tiltWeight c D n q) (j : ℤ) =
      ((c j : ℝ) * ((n : ℝ)/(q : ℝ))^j) /
        (∑ i ∈ Finset.range (D+1), (c i : ℝ) * ((n : ℝ)/(q : ℝ))^i) := by
  unfold normalized
  rw [tiltWeight_at c D n q j hj hq, mass_tiltWeight c D n q hq]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  by_cases hs : (∑ i ∈ Finset.range (D+1), (c i : ℝ) *
      ((n : ℝ)/(q : ℝ))^i) = 0
  · simp [hs]
  · field_simp [pow_ne_zero D hqR, hs]
    all_goals ring

/-- Exact flooring of each probability needs only two units of
one-sided second-difference payment. -/
theorem floor_delta_bound (p0 p1 p2 r0 r1 r2 : ℝ)
    (h0 : r0 ≤ p0) (h1 : p1 ≤ r1+1) (h2 : p2 ≤ r2+1) :
    2*r0-r1-r2-2 ≤ 2*p0-p1-p2 := by linarith

/-- Exact rational bad-event budget used in section 4 of PR #162.
The middle three terms are precisely the binomial lower tail. -/
def badMass (p r C : ℚ) : ℚ :=
  C*r^65 + ((1-p)^128 + 128*p*(1-p)^127 +
    8128*p^2*(1-p)^126) + 16*C*r^257

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem outer_bad_budget :
    8*(4/7 : ℚ)^256 < 1/2 ∧
    badMass (3/8) (4/7) 33 < 1/10^13 ∧
    4*badMass (3/8) (4/7) 33/(3/8)^3 < 1/10^12 ∧
    (1/2^38 : ℚ)*(2-10^9*badMass (3/8) (4/7) 33) -
      4*badMass (3/8) (4/7) 33/(3/8)^3 > 1/2^38 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem central_bad_budget :
    8*(10/19 : ℚ)^256 < 1/2 ∧
    badMass (9/10) (10/19) 100 < 1/10^15 ∧
    4*badMass (9/10) (10/19) 100/(9/10)^3 < 1/10^14 ∧
    (1/2^44 : ℚ)*(2-10^9*badMass (9/10) (10/19) 100) -
      4*badMass (9/10) (10/19) 100/(9/10)^3 > 1/2^44 := by
  decide +kernel

#print axioms normalized_tiltWeight
#print axioms outer_bad_budget
#print axioms central_bad_budget

#print axioms check_global
#print axioms check_sound
#print axioms tiltWeight_at
#print axioms tilt_check_sound
#print axioms normalization_coordinate

end Swarm.BBFM7.CentralExactCertificate
