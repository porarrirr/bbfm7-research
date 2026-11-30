import BBFM.Results
import BBFM.Binary.GeometricLC
import BBFM.Binary.Unimodality.FiniteBases
import Swarm.Contributions.BBFM7Reduction

open Polynomial
namespace Swarm.BBFM7

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Log-concavity on the lower half of every even numerator is enough for the
full corrected binary conjecture.  The upper half follows from the proved
support and reflection symmetry of the exact source polynomial. -/
theorem evenLowerHalfSuffices
    (h : ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ BinaryResearch.center (2 * m) →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        ((numB (2 * m)).coeff k) ^ 2) :
    BBFM.RevisedConjecture7 := by
  intro n hn k hk
  rw [BinaryResearch.numB_even_part n]
  have hm : 3 ≤ n / 2 := by omega
  have hlc : BinaryResearch.CoeffLogConcave (numB (2 * (n / 2))) := by
    apply BinaryResearch.logconcave_of_symmetric_lower _ (BinaryResearch.center (2 * (n / 2)))
      (BinaryResearch.numB_support _) (BinaryResearch.numB_symmetry _)
    intro j hj0 hjhi
    exact h (n / 2) hm j hj0 hjhi
  exact hlc k hk

/-- The weak synchronization inequality of Gross--Mansour--Tucker--Wang for
two integer-coefficient polynomials. -/
def WeaklySynchronized (P Q : ℤ[X]) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    P.coeff (k - 1) * Q.coeff (k + 1) +
        P.coeff (k + 1) * Q.coeff (k - 1) ≤
      2 * P.coeff k * Q.coeff k

/-- Weak synchronization is exactly the cross-term input needed to add two
coefficientwise log-concave polynomials. -/
theorem logconcave_add_of_weaklySynchronized (P Q : ℤ[X])
    (hP : BinaryResearch.CoeffLogConcave P) (hQ : BinaryResearch.CoeffLogConcave Q)
    (hs : WeaklySynchronized P Q) :
    BinaryResearch.CoeffLogConcave (P + Q) := by
  intro k hk
  have hPk := hP k hk
  have hQk := hQ k hk
  have hsk := hs k hk
  rw [coeff_add, coeff_add, coeff_add]
  nlinarith

/-- Sliding three-term checker for a finite coefficient list, with zero
padding on the right. This checker shape is also used in draft PR #13; here it
is integrated into the synchronization reduction and verified locally. -/
def tripleCheck : List ℕ → Bool
  | a :: b :: p =>
      decide (a * p.headD 0 ≤ b ^ 2) && tripleCheck (b :: p)
  | _ => true

theorem tripleCheck_sound (p : List ℕ) (h : tripleCheck p = true) (j : ℕ) :
    p[j]?.getD 0 * p[j + 2]?.getD 0 ≤ (p[j + 1]?.getD 0) ^ 2 := by
  induction p generalizing j with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => cases j <;> simp
    | cons b p =>
      simp only [tripleCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      cases j with
      | zero =>
        cases p with
        | nil => simp
        | cons x p => simpa using h.1
      | succ j => simpa [Nat.succ_eq_add_one, Nat.add_assoc] using ih h.2 j

theorem listPoly_logconcave (p : List ℕ) (h : tripleCheck p = true) :
    BinaryResearch.CoeffLogConcave (BinaryCertificate.listPoly p) := by
  intro k hk
  have hh := tripleCheck_sound p h (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega,
    show k - 1 + 1 = k by omega] at hh
  simp only [BinaryCertificate.listPoly_coeff]
  exact_mod_cast hh

/-- Kernel-checked log-concavity of the exact numerators at every even index
in the certified finite base range `6 ≤ 2m ≤ 96`. -/
theorem numB_logconcave_even_le96 (m : ℕ) (hm : 3 ≤ m) (hm48 : m ≤ 48) :
    BinaryResearch.CoeffLogConcave (numB (2 * m)) := by
  interval_cases m
  · rw [← BinaryCertificate.Bases.numerator006]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator008]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator010]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator012]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator014]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator016]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator018]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator020]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator022]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator024]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator026]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator028]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator030]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator032]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator034]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator036]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator038]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator040]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator042]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator044]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator046]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator048]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator050]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator052]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator054]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator056]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator058]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator060]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator062]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator064]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator066]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator068]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator070]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator072]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator074]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator076]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator078]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator080]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator082]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator084]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator086]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator088]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator090]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator092]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator094]
    exact listPoly_logconcave _ (by decide +kernel)
  · rw [← BinaryCertificate.Bases.numerator096]
    exact listPoly_logconcave _ (by decide +kernel)

/-- The geometric summand in the exact even recurrence. -/
noncomputable def geometricSummand (m : ℕ) : ℤ[X] :=
  BinaryResearch.jump m * numB (2 * m)

/-- The dyadically refined half-index summand in the exact even recurrence. -/
noncomputable def refinedSummand (m : ℕ) : ℤ[X] :=
  (1 + X) ^ (2 * m + 2) * (numB (m + 1)).comp (X ^ 2)

/-- Reduction of the full conjecture to finite small cases plus synchronization
of the two exact recurrence summands at large even indices.

The three large-index hypotheses are deliberately explicit: they are the
log-concavity of the geometric summand, the log-concavity of the refined
summand, and their weak synchronization.  No part of this theorem assumes
those unproved statements. -/
theorem largeSynchronizationSuffices
    (hsmall : ∀ m : ℕ, 3 ≤ m → m ≤ 48 → ∀ k : ℕ, 1 ≤ k →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        ((numB (2 * m)).coeff k) ^ 2)
    (hgeo : ∀ m : ℕ, 48 ≤ m → BinaryResearch.CoeffLogConcave (geometricSummand m))
    (href : ∀ m : ℕ, 48 ≤ m → BinaryResearch.CoeffLogConcave (refinedSummand m))
    (hsync : ∀ m : ℕ, 48 ≤ m → WeaklySynchronized (geometricSummand m) (refinedSummand m)) :
    BBFM.RevisedConjecture7 := by
  apply evenParametersSuffice
  intro m hm k hk
  by_cases hm48 : m ≤ 48
  · exact hsmall m hm hm48 k hk
  · have hmge : 48 ≤ m - 1 := by omega
    have hstep : 2 * m = 2 * (m - 1) + 2 := by omega
    rw [hstep, BinaryResearch.numB_even_recurrence (m - 1)]
    change (geometricSummand (m - 1) + refinedSummand (m - 1)).coeff (k - 1) *
        (geometricSummand (m - 1) + refinedSummand (m - 1)).coeff (k + 1) ≤
      ((geometricSummand (m - 1) + refinedSummand (m - 1)).coeff k) ^ 2
    exact logconcave_add_of_weaklySynchronized _ _
      (hgeo (m - 1) hmge) (href (m - 1) hmge) (hsync (m - 1) hmge) k hk

/-- The finite base is now certified, so the full conjecture is reduced
exactly to large-index log-concavity and weak synchronization of the two exact
recurrence summands. -/
theorem largeSynchronizationSufficesWithCertificates
    (hgeo : ∀ m : ℕ, 48 ≤ m → BinaryResearch.CoeffLogConcave (geometricSummand m))
    (href : ∀ m : ℕ, 48 ≤ m → BinaryResearch.CoeffLogConcave (refinedSummand m))
    (hsync : ∀ m : ℕ, 48 ≤ m → WeaklySynchronized (geometricSummand m) (refinedSummand m)) :
    BBFM.RevisedConjecture7 :=
  largeSynchronizationSuffices
    (fun m hm hm48 k hk => numB_logconcave_even_le96 m hm hm48 k hk) hgeo href hsync

end Swarm.BBFM7
