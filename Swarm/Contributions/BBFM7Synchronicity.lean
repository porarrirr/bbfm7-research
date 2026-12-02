import Swarm.Contributions.BBFM7Reduction
import BBFM.Binary.GeometricLC
import BBFM.Binary.Unimodality.Bases.N006
import BBFM.Binary.Unimodality.Bases.N008
import BBFM.Binary.Unimodality.Bases.N016

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7Synchronicity

/-- Integer-indexed log-concavity, with zero padding outside a finite coefficient range. -/
def SeqLogConcave (a : ℤ → ℤ) : Prop :=
  ∀ z : ℤ, a (z - 1) * a (z + 1) ≤ a z ^ 2

/-- Weak synchronicity: exactly the cross-term inequality needed for addition. -/
def WeaklySynchronized (a b : ℤ → ℤ) : Prop :=
  ∀ z : ℤ,
    a (z - 1) * b (z + 1) + a (z + 1) * b (z - 1) ≤ 2 * a z * b z

/-- Partial synchronicity in the Hu–Wang–Zhao–Zhao rectangle form. -/
def PartiallySynchronized (a b : ℤ → ℤ) : Prop :=
  ∀ m n : ℤ, n ≤ m →
    a (m + 1) * b (n - 1) + a (n - 1) * b (m + 1) ≤
      a m * b n + a n * b m

theorem PartiallySynchronized.weaklySynchronized {a b : ℤ → ℤ}
    (h : PartiallySynchronized a b) : WeaklySynchronized a b := by
  intro z
  have hh := h z z le_rfl
  ring_nf at hh ⊢
  exact hh

/-- Addition of weakly synchronized log-concave sequences is log-concave. -/
theorem seqLogConcave_add {a b : ℤ → ℤ}
    (ha : SeqLogConcave a) (hb : SeqLogConcave b)
    (hs : WeaklySynchronized a b) :
    SeqLogConcave (fun z => a z + b z) := by
  intro z
  have haa := ha z
  have hbb := hb z
  have hcc := hs z
  ring_nf at haa hbb hcc ⊢
  nlinarith

theorem WeaklySynchronized.symm {a b : ℤ → ℤ}
    (h : WeaklySynchronized a b) : WeaklySynchronized b a := by
  intro z
  have hh := h z
  nlinarith

theorem PartiallySynchronized.symm {a b : ℤ → ℤ}
    (h : PartiallySynchronized a b) : PartiallySynchronized b a := by
  intro m n hnm
  have hh := h m n hnm
  nlinarith

lemma seqLogConcave_coeff (P : ℤ[X])
    (h : SeqLogConcave (intCoeff P)) (k : ℕ) (hk : 1 ≤ k) :
    P.coeff (k - 1) * P.coeff (k + 1) ≤ P.coeff k ^ 2 := by
  have hz := h (k : ℤ)
  have hkm : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hkp : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
  rw [hkm, hkp, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hz
  exact hz

/-- Kernel-computed finite base at `n = 6`. The recurrence-summand
synchronization pattern is not required this low. -/
theorem numB6_logconcave : CoeffLogConcave (numB 6) := by
  apply logconcave_of_symmetric_lower _ (center 6)
    (numB_support 6) (numB_symmetry 6)
  intro k hk0 hkhi
  have hc : center 6 = 5 := by decide +kernel
  rw [hc] at hkhi
  interval_cases k <;>
    rw [← BinaryCertificate.Bases.numerator006] <;>
    simp only [BinaryCertificate.listPoly_coeff, BinaryCertificate.Bases.p006] <;>
    decide +kernel

/-- Kernel-computed finite base at `n = 8`. -/
theorem numB8_logconcave : CoeffLogConcave (numB 8) := by
  apply logconcave_of_symmetric_lower _ (center 8)
    (numB_support 8) (numB_symmetry 8)
  intro k hk0 hkhi
  have hc : center 8 = 12 := by decide +kernel
  rw [hc] at hkhi
  interval_cases k <;>
    rw [← BinaryCertificate.Bases.numerator008] <;>
    simp only [BinaryCertificate.listPoly_coeff, BinaryCertificate.Bases.p008] <;>
    decide +kernel

/-- Kernel-computed finite base at `n = 16`. The geometric summand alone has
central Turan failures here, although the full numerator is log-concave. -/
theorem numB16_logconcave : CoeffLogConcave (numB 16) := by
  apply logconcave_of_symmetric_lower _ (center 16)
    (numB_support 16) (numB_symmetry 16)
  intro k hk0 hkhi
  have hc : center 16 = 32 := by decide +kernel
  rw [hc] at hkhi
  interval_cases k <;>
    rw [← BinaryCertificate.Bases.numerator016] <;>
    simp only [BinaryCertificate.listPoly_coeff, BinaryCertificate.Bases.p016] <;>
    decide +kernel

/-- Reduction of the full conjecture to log-concavity and weak synchronicity
of the two exact recurrence summands.  Partial synchronicity implies the third
hypothesis and is preserved by suitable convolutions in the cited combinatorial
framework, so this isolates the remaining mathematical obligation. -/
theorem proof_of_recurrenceSummandSynchronization
    (h : ∀ m : ℕ, 5 ≤ m → m ≠ 8 →
      SeqLogConcave (intCoeff (jump (m - 1) * numB (2 * (m - 1)))) ∧
      SeqLogConcave (intCoeff ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2))) ∧
      WeaklySynchronized
        (intCoeff (jump (m - 1) * numB (2 * (m - 1))))
        (intCoeff ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)))) :
    BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.evenParametersSuffice
  intro m hm k hk
  by_cases hsmall : m < 5
  · interval_cases m
    · exact numB6_logconcave k hk
    · exact numB8_logconcave k hk
  by_cases hm8 : m = 8
  · subst m
    exact numB16_logconcave k hk
  have hm5 : 5 ≤ m := by omega
  let G : ℤ[X] := jump (m - 1) * numB (2 * (m - 1))
  let S : ℤ[X] := (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)
  have hh := h m hm5 hm8
  have hsum0 : SeqLogConcave (fun z => intCoeff G z + intCoeff S z) := by
    dsimp only [G, S] at hh ⊢
    exact seqLogConcave_add hh.1 hh.2.1 hh.2.2
  have hsum : SeqLogConcave (intCoeff (G + S)) := by
    intro z
    have hz := hsum0 z
    dsimp only at hz
    rw [← intCoeff_add G S (z - 1), ← intCoeff_add G S (z + 1),
      ← intCoeff_add G S z] at hz
    exact hz
  have hcoeff := seqLogConcave_coeff (G + S) hsum k hk
  have heq : numB (2 * m) = G + S := by
    rw [show 2 * m = 2 * (m - 1) + 2 by omega,
      numB_even_recurrence (m - 1)]
    dsimp only [G, S]
    rw [show 2 * (m - 1) + 2 = 2 * m by omega,
      show m - 1 + 1 = m by omega]
  rw [← heq] at hcoeff
  exact hcoeff

end Swarm.BBFM7Synchronicity
