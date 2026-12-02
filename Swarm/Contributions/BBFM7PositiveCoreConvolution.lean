import Swarm.Contributions.BBFM7PositiveCoreExactBudget
import BBFM.Binary.LogConcavity.UniformClosure

open Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.PositiveCore

namespace Swarm.BBFM7.PositiveCoreConvolution

lemma uniform_two : (uniform 2 : ℤ[X]) = 1 + X := by
  norm_num [uniform, Finset.sum_range_succ]

lemma interval_zero_nat {P : ℤ[X]} {lo hi : ℤ}
    (h : BinaryPowerClosure.IntervalPositive (intCoeff P) lo hi)
    (k : ℕ) (hk : hi < (k : ℤ)) : P.coeff k = 0 := by
  have hn := h.2.1 ((k : ℤ))
  rw [intCoeff_nat] at hn
  by_contra hp
  have hpos : 0 < P.coeff k := lt_of_le_of_ne hn (Ne.symm hp)
  have hz : 0 < intCoeff P (k : ℤ) := by rwa [intCoeff_nat]
  exact (not_le_of_gt hk) (h.2.2 _ |>.mp hz).2

lemma interval_pos_nat {P : ℤ[X]} {lo hi : ℤ}
    (h : BinaryPowerClosure.IntervalPositive (intCoeff P) lo hi)
    (k : ℕ) (hk0 : lo ≤ (k : ℤ)) (hk1 : (k : ℤ) ≤ hi) : 0 < P.coeff k := by
  have hz := (h.2.2 (k : ℤ)).mpr ⟨hk0, hk1⟩
  rwa [intCoeff_nat] at hz

/-- Ordinary log-concavity of the positive core survives the two Bernoulli
factors occurring in the exact positive-core decomposition. -/
theorem lc_binomial_two_core (m : ℕ) (hm : 2 ≤ m)
    (hlc : CoeffLogConcave (core m)) :
    CoeffLogConcave ((1 + X) ^ 2 * core m) := by
  let D : ℕ := 2 * center (2 * m) - 2
  have hcen : 2 ≤ center (2 * m) := by rw [center_double]; omega
  have hd : (D : ℤ) = 2 * (center (2 * m) : ℤ) - 2 := by dsimp [D]; omega
  have hI0 := core_interval m hm
  rw [← hd] at hI0
  have hsupport0 : ∀ k : ℕ, D < k → (core m).coeff k = 0 := by
    intro k hk
    exact interval_zero_nat hI0 k (by omega)
  have hpos0 : ∀ k : ℕ, k ≤ D → 0 < (core m).coeff k := by
    intro k hk
    exact interval_pos_nat hI0 k (by omega) (by omega)
  have hstep1 : ∀ k : ℕ, 1 ≤ k →
      ((1 + X) * core m).coeff (k - 1) * ((1 + X) * core m).coeff (k + 1) ≤
        ((1 + X) * core m).coeff k ^ 2 := by
    intro k hk
    have h := BinaryLC.logconcave_mul_uniform (core m) D 2
      hsupport0 hpos0 hlc k hk
    rw [uniform_two] at h
    have hpoly : core m * (1 + X) = (1 + X) * core m := mul_comm _ _
    rwa [hpoly] at h
  let Q : ℤ[X] := (1 + X) * core m
  have hI1 : BinaryPowerClosure.IntervalPositive (intCoeff Q) 0 ((D : ℤ) + 1) := by
    dsimp [Q]
    have h := BinaryPowerClosure.bernoulli_polynomial_interval (core m) 0 (D : ℤ) hI0
    simpa [add_comm] using h
  have hsupport1 : ∀ k : ℕ, D + 1 < k → Q.coeff k = 0 := by
    intro k hk
    exact interval_zero_nat hI1 k (by omega)
  have hpos1 : ∀ k : ℕ, k ≤ D + 1 → 0 < Q.coeff k := by
    intro k hk
    exact interval_pos_nat hI1 k (by omega) (by omega)
  intro k hk
  have h := BinaryLC.logconcave_mul_uniform Q (D + 1) 2
    hsupport1 hpos1 hstep1 k hk
  rw [uniform_two] at h
  have hq : Q * (1 + X) = (1 + X) ^ 2 * core m := by
    dsimp [Q]
    ring
  rwa [hq] at h

/-- The remaining positive-core problem after convolution: ordinary LC of the
core itself, plus only the exact odd-position zero-block budget. -/
def CoreLCAndOddBudgetObstruction : Prop :=
  (∀ m : ℕ, 50 ≤ m → CoeffLogConcave (core m)) ∧
    (∀ m : ℕ, 50 ≤ m → ∀ u : ℕ,
      let F : ℤ[X] := (1 + X)^2 * core m
      let T : ℤ[X] := zeroBlock (2*m)
      F.coeff (2*u) * T.coeff (2*u+2) +
        F.coeff (2*u+2) * T.coeff (2*u) +
        T.coeff (2*u) * T.coeff (2*u+2) ≤
      F.coeff (2*u+1)^2 - F.coeff (2*u) * F.coeff (2*u+2))

theorem correctedBinaryLogConcavity_of_coreLC_and_oddBudget
    (hcore : CoreLCAndOddBudgetObstruction) :
    CorrectedBinaryLogConcavity := by
  apply Swarm.BBFM7.PositiveCoreExactBudget.correctedBinaryLogConcavity_of_exactBudget
  constructor
  · intro m hm u hu
    have hlc := lc_binomial_two_core m (by omega) (hcore.1 m hm)
    have hk : 1 ≤ 2*u := by omega
    have h := hlc (2*u) hk
    exact h
  · exact hcore.2

#print axioms correctedBinaryLogConcavity_of_coreLC_and_oddBudget

end Swarm.BBFM7.PositiveCoreConvolution
