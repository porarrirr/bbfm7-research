import Swarm.Contributions.BBFM7TerminalObstructionReduction
import Swarm.Contributions.BBFM7CentralPower
import Swarm.Contributions.BBFM7CentralVariationReduction

/-!
# Terminal reduction after the linear central chord bypass

The mixed-slope estimate is not needed where the unconditional linear central
chord band proves power-concavity directly.  This module threads that bypass
through the same strong double-PC induction.
-/

open Polynomial BinaryShape BinaryResearch BinaryCertificate
open Swarm.BBFM7DoublePC Swarm.BBFM7.SlopeRatioAssembly

namespace Swarm.BBFM7.CentralTerminalReduction

/-- The slope complement after removing positions covered by the dyadic
linear central chord band. -/
def CentralAwareGrowingSlopeComplement : Prop :=
  ∀ m k : ℕ, 50 ≤ m → 1 ≤ k → k ≤ center (2*m) →
    (k < 512 ∨ m < 1024*(k+1) ∨ m^2 < 256*k^3 ∨ center (2*m) < k+1) →
    center (2*m) > k + 2^(Nat.log 2 m) →
    slopeInequality m k

theorem slopeProximity_of_centralAware_complement (m : ℕ)
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i))
    (hcomp : CentralAwareGrowingSlopeComplement) :
    ∀ k : ℕ, 50 ≤ m → 1 ≤ k → k ≤ center (2*m) →
      center (2*m) > k + 2^(Nat.log 2 m) → slopeInequality m k := by
  intro k hm hk hkc houtside
  by_cases hb : k < 512 ∨ m < 1024*(k+1) ∨ m^2 < 256*k^3 ∨ center (2*m) < k+1
  · exact hcomp m k hm hk hkc hb houtside
  · push Not at hb
    exact growing_slope_proximity m k (by omega) (by omega) (by omega) (by omega) hpc

theorem correctedBinaryLogConcavity_of_reverseTransfer_and_centralAwareGrowingSlopeComplement
    (hreverse : Swarm.BBFM7.InductiveResidualReduction.ReverseResidualTransfer)
    (hcomp : CentralAwareGrowingSlopeComplement) :
    CorrectedBinaryLogConcavity := by
  apply doublePC_implies_correctedBinaryLogConcavity
  apply evenDoublePC_suffices
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hsmall : m ≤ 49
    · exact numB_doublePC_even_le98 m hm hsmall
    · have hm50 : 50 ≤ m := by omega
      have hrec : numB (2 * m) =
          jump (m - 1) * numB (2 * (m - 1)) +
          (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2) := by
        have hr := numB_even_recurrence (m - 1)
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
          show m - 1 + 1 = m by omega] using hr
      have hshape_summands := source_recurrence_summands_shape (m - 1) (by omega)
      have hAsh : HasShape (jump (m - 1) * numB (2 * (m - 1))) (2 * center (2 * m)) := by
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega] using hshape_summands.1
      have hBsh : HasShape ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) (2 * center (2 * m)) := by
        simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
          show m - 1 + 1 = m by omega] using hshape_summands.2
      have hA0 : 0 < (jump (m - 1) * numB (2 * (m - 1))).coeff 0 := by
        rw [Polynomial.mul_coeff_zero, jump_coeff_zero, one_mul]
        exact numB_coeff_pos (2 * (m - 1)) (by omega) 0 (by omega)
      have hB0 : 0 < ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff 0 := by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X, add_zero, one_pow, one_mul,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
          ← Polynomial.coeff_zero_eq_eval_zero]
        exact numB_coeff_pos m (by omega) 0 (by omega)
      have hpcfam : ∀ i : ℕ, 6 ≤ i → i ≤ m →
          PowerConcave (2*(i : ℤ)-1) (numB i) := by
        intro i hi him
        exact half_doublePC_of_even i hi (ih (i / 2) (by omega) (by omega))
      have hhalf : PowerConcave (2 * (m : ℤ) - 1) (numB m) :=
        hpcfam m (by omega) le_rfl
      have hBpcglobal : PowerConcave (2*(m : ℤ)-1)
          ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) :=
        smoothing_doublePC m (by omega) hhalf
      have hprev : PowerConcave (4 * ((m - 1 : ℕ) : ℤ) - 1) (numB (2 * (m - 1))) :=
        ih (m - 1) (by omega) (by omega)
      have hgeom : PowerConcave (4 * (m : ℤ) - 1)
          (jump (m - 1) * numB (2 * (m - 1))) :=
        Swarm.BBFM7.GeometricPower.doublePC_geometric_of_residual m hm50
          (hreverse m hm50 hprev)
      have hslopefull := slopeProximity_of_centralAware_complement m hpcfam hcomp
      let r : ℕ := Nat.log 2 m
      have hrlo : 2^r ≤ m := by dsimp [r]; exact Nat.pow_log_le_self 2 (by omega)
      have hrhi : m < 2^(r+1) := by
        dsimp [r]
        simpa [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      have hr4 : 4 ≤ r := by
        by_contra h
        have hp : 2^(r+1) ≤ 2^5 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
        norm_num at hp
        omega
      have hnumshape := numB_shape (2*m) (by omega)
      apply powerConcave_of_lower_half (4*(m : ℤ)-1) (numB (2*m)) (2*center (2*m)) hnumshape
      intro k hk
      by_cases hk0 : k = 0
      · subst k
        rw [hrec]
        have hlA : intCoeff (jump (m - 1) * numB (2 * (m - 1))) ((0 : ℕ) - 1 : ℤ) = 0 :=
          intCoeff_eq_zero_of_neg _ (by omega)
        have hlB : intCoeff ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) ((0 : ℕ) - 1 : ℤ) = 0 :=
          intCoeff_eq_zero_of_neg _ (by omega)
        have hmA : intCoeff (jump (m - 1) * numB (2 * (m - 1))) ((0 : ℕ) : ℤ) =
            (jump (m - 1) * numB (2 * (m - 1))).coeff 0 := intCoeff_nat _ 0
        have hmB : intCoeff ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) ((0 : ℕ) : ℤ) =
            ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff 0 := intCoeff_nat _ 0
        have hrA : intCoeff (jump (m - 1) * numB (2 * (m - 1))) (((0 : ℕ) : ℤ) + 1) =
            (jump (m - 1) * numB (2 * (m - 1))).coeff 1 := by
          rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num, intCoeff_nat]
        have hrB : intCoeff ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)) (((0 : ℕ) : ℤ) + 1) =
            ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff 1 := by
          rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num, intCoeff_nat]
        rw [intCoeff_add, intCoeff_add, intCoeff_add, hlA, hlB, add_zero, hmA, hmB, hrA, hrB]
        have h1 : PowerConcaveAt (4 * (m : ℤ) - 1) 0
            ((jump (m - 1) * numB (2 * (m - 1))).coeff 0)
            ((jump (m - 1) * numB (2 * (m - 1))).coeff 1) := by
          have hz := hgeom 0
          rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hlA, hmA, hrA] at hz
          exact hz
        have h2 : PowerConcaveAt (4 * (m : ℤ) - 1) 0
            (((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff 0)
            (((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff 1) := by
          have hz := (powerConcave_mono_of_shape _ (2*center (2*m))
            (2*(m : ℤ)-1) (4*(m : ℤ)-1) (by omega) (by omega) hBsh hB0 hBpcglobal) 0
          rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hlB, hmB, hrB] at hz
          exact hz
        exact powerConcaveAt_add_zero (4 * (m : ℤ) - 1) _ _ _ _ h1 h2 hA0 hB0
      · have hk1 : 1 ≤ k := by omega
        have hkc : k ≤ center (2*m) := by omega
        by_cases hcenter : k = center (2*m)
        · subst k
          have he1 : ((center (2*m):ℕ):ℤ)-1 = ((center (2*m)-1:ℕ):ℤ) := by omega
          have he2 : ((center (2*m):ℕ):ℤ)+1 = ((center (2*m)+1:ℕ):ℤ) := by omega
          rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat]
          exact Swarm.BBFM7.CentralPower.powerConcaveAt_center_of_shape
            (numB (2*m)) (center (2*m)) (4*(m : ℤ)-1) (by omega) (by omega) hnumshape
        · by_cases hband : center (2*m) ≤ k + 2^r
          · have hd := Swarm.BBFM7.CentralPower.linear_band_powerConcaveAt m r k
              (4*(m : ℤ)-1) hr4 hrlo hrhi (by omega) hk1 (by omega) hband
            have he1 : (k:ℤ)-1 = ((k-1:ℕ):ℤ) := by omega
            have he2 : (k:ℤ)+1 = ((k+1:ℕ):ℤ) := by omega
            rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat]
            exact hd
          · have houtside : center (2*m) > k + 2^r := by omega
            rw [hrec]
            have he1 : (k:ℤ)-1 = ((k-1:ℕ):ℤ) := by omega
            have he2 : (k:ℤ)+1 = ((k+1:ℕ):ℤ) := by omega
            rw [intCoeff_add, intCoeff_add, intCoeff_add,
              he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat,
              intCoeff_nat, intCoeff_nat, intCoeff_nat]
            have h1 : PowerConcaveAt (4 * (m : ℤ) - 1)
                ((jump (m - 1) * numB (2 * (m - 1))).coeff (k - 1))
                ((jump (m - 1) * numB (2 * (m - 1))).coeff k)
                ((jump (m - 1) * numB (2 * (m - 1))).coeff (k + 1)) := by
              have hz := hgeom (k : ℤ)
              rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hz
              exact hz
            have h2 : PowerConcaveAt (2 * (m : ℤ) - 1)
                (((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff (k - 1))
                (((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff k)
                (((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff (k + 1)) := by
              have hz := hBpcglobal (k : ℤ)
              rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hz
              exact hz
            have hAk : 0 < (jump (m - 1) * numB (2 * (m - 1))).coeff k :=
              shape_coeff_pos _ _ hAsh hA0 k (by omega)
            have hBk : 0 < ((1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)).coeff k :=
              shape_coeff_pos _ _ hBsh hB0 k (by omega)
            exact powerConcaveAt_add_of_double_slack (m : ℤ) _ _ _ _ _ _ (by omega)
              hAk (hBsh.nonneg _) hBk (hBsh.nonneg _) h1 h2
              (hslopefull k hm50 hk1 hkc houtside)

#print axioms slopeProximity_of_centralAware_complement
#print axioms correctedBinaryLogConcavity_of_reverseTransfer_and_centralAwareGrowingSlopeComplement

theorem correctedBinaryLogConcavity_of_outsideCentralNegativeVariation_and_centralAwareSlope
    (hv : Swarm.BBFM7.CentralVariationReduction.OutsideCentralNegativeVariationObstruction)
    (hcomp : CentralAwareGrowingSlopeComplement) :
    CorrectedBinaryLogConcavity := by
  exact correctedBinaryLogConcavity_of_reverseTransfer_and_centralAwareGrowingSlopeComplement
    (Swarm.BBFM7.CentralVariationReduction.reverseResidualTransfer_of_outsideCentralNegativeVariation hv)
    hcomp

#print axioms correctedBinaryLogConcavity_of_outsideCentralNegativeVariation_and_centralAwareSlope

end Swarm.BBFM7.CentralTerminalReduction
