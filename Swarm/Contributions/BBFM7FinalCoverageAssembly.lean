import BBFM.Binary.Results
import Swarm.Contributions.BBFM7TerminalRegionContract
import Swarm.Contributions.BBFM7CompositionActualEdge
import Swarm.Contributions.BBFM7LiteralLargeShiftLC
import Swarm.Contributions.BBFM7GlobalQuarticCurvature
import Swarm.Contributions.BBFM7CentralConcreteBand

/-! Assemble the strict even lower interior from the original source endpoints,
the reduced finite base, and the remaining moderate, small and central inputs. -/

namespace Swarm.BBFM7.FinalCoverageAssembly

open Swarm.BBFM7Structural
open SourcePathKernel.JointFourier.CenteredBits (levelRow_div levelTilt_pow refMean)

theorem refMean_eq_fineMean (d m : ℕ) (z : ℝ) :
    refMean d m z = CentralIntervalChain.fineMean m d z := by
  unfold refMean CentralIntervalChain.fineMean
  apply Finset.sum_congr rfl
  intro i _
  simp only [CentralIntervalChain.fineTerm, levelRow_div, levelTilt_pow, Nat.cast_pow,
    Nat.cast_ofNat, RetainedFourier.GoodPath.probability, CentralIntervalChain.probability]

theorem refMean_eq_outerMean (m : ℕ) (z : ℝ) :
    refMean (Nat.log 2 m + 1) m z = OuterEndpoints.mean m z :=
  (refMean_eq_fineMean _ _ _).trans rfl

theorem refMean_eq_referenceMean (m : ℕ) (N : ℝ) :
    refMean (Nat.log 2 m + 1) m (Real.exp (-(N / (m : ℝ)))) =
      ExactSaddleOverlap.referenceMean m N :=
  (refMean_eq_fineMean _ _ _).trans (ShiftFourCoverage.central_reference_eq m N)

/-- Depths beyond the last dyadic scale give the same moderate shift. -/
theorem moderateShift_eq_refMean (m r : ℕ) (z : ℝ) :
    OuterEndpoints.moderateShift m z =
      refMean (Nat.log 2 m + 1 + r) m z - 4 / (1 - z) := by
  unfold OuterEndpoints.moderateShift
  rw [AdaptiveBellmanCoordinate.refMean_pad (Nat.log 2 m + 1) m r z
    (Nat.lt_pow_succ_log_self (by decide) m), refMean_eq_outerMean]

/-- The count used in geometric coverage is exactly the source effective count. -/
theorem shift_four_coordinates (m : ℕ) (N : ℝ)
    (hm : 0 < m) (hN : 128 ≤ N) (hNhi : N ≤ (m : ℝ) / 8) :
    let lam := N / (m : ℝ)
    0 < lam ∧ lam ≤ 1 / 8 ∧ (m : ℝ) * lam = N ∧
      ExactSaddleOverlap.saddle m 4 N =
        refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - 4 / lam := by
  simpa only [OuterEndpoints.meanL, ← refMean_eq_outerMean] using
    TerminalCutAudit.shift_four_parameter m N hm hN hNhi

/-- Finite comparisons below the integer central cutoff, with full strict
interior coverage on rows below the first replay row. -/
def FiniteInteriorLC : Prop :=
  ∀ m k : ℕ, 3 ≤ m → m < 2048 → 2 ≤ k →
    k + 1 < BinaryResearch.center (2 * m) →
    (m < 512 ∨ k < TerminalCutAudit.finiteCut m) →
    CoefficientLC (numB (2 * m)) k

/-- Original source LC at a moderate shifted saddle in the strict interior. -/
def ModerateInteriorLC : Prop :=
  ∀ (m k : ℕ) (z : ℝ), 2048 ≤ m → 100 ≤ k →
    k + 1 < BinaryResearch.center (2 * m) →
    1 / 3 ≤ z → z ≤ 8 / 9 →
    (k : ℝ) = refMean (Nat.log 2 m + 1) m z - 4 / (1 - z) →
    CoefficientLC (numB (2 * m)) k

/-- The small-tilt comparisons below the verified quartic endpoint. -/
def SmallInteriorLC : Prop :=
  ∀ (m k : ℕ) (lam : ℝ), 2048 ≤ m → 100 ≤ k →
    k + 1 < BinaryResearch.center (2 * m) →
    0 < lam → lam ≤ 1 / 8 → 128 ≤ (m : ℝ) * lam → (m : ℝ) * lam < 20000 →
    (k : ℝ) = refMean (Nat.log 2 m + 1) m (Real.exp (-lam)) - 4 / lam →
    CoefficientLC (numB (2 * m)) k

theorem central_lc_of_replay (h : CentralConcreteBand.fullReplay = true)
    (m k : ℕ) (hm : 512 ≤ m) (hk : 1 ≤ k)
    (hlo : CentralIntervalChain.fineMean m (Nat.log 2 m + 1)
      (Real.exp (-(128 / (m : ℝ)))) - 5 * (m : ℝ) / 128 ≤ (k : ℝ))
    (hhi : (k : ℝ) ≤ (BinaryResearch.center (2 * m) : ℝ)) :
    CoefficientLC (numB (2 * m)) k :=
  (CentralConcreteBand.actual_numB_central_lc_concrete h m (Nat.log 2 m + 1) k hm
    (Nat.lt_pow_succ_log_self (by decide) m) hk (by simpa only [neg_div] using hlo) hhi).le

private theorem small_lc_of_count (hsmall : SmallInteriorLC)
    (m k : ℕ) (hm : 2048 ≤ m) (hk : 100 ≤ k)
    (hki : k + 1 < BinaryResearch.center (2 * m))
    (N : ℝ) (hN : 128 ≤ N) (hNu : N ≤ (m : ℝ) / 8)
    (he : ExactSaddleOverlap.saddle m 4 N = (k : ℝ)) :
    CoefficientLC (numB (2 * m)) k := by
  obtain ⟨hpos, hle, hcount, hshift⟩ := shift_four_coordinates m N (by omega) hN hNu
  have hsource := he.symm.trans hshift
  by_cases hcut : N < 20000
  · exact hsmall m k _ hm hk hki hpos hle (by simpa only [hcount] using hN)
      (by simpa only [hcount] using hcut) hsource
  · exact GlobalQuarticDamping.unconditional_outer_lc_20k m k _ 4 hpos hle
      (by rw [hcount]; exact le_of_not_gt hcut) (by norm_num) (by norm_num)
      (by omega) hsource

/-- The exact strict-interior input of the structural reduction. The finite
branch uses the central replay at and above the integer cutoff. On larger rows
the verified geometric partition joins the edge through 99, the large and
moderate tilts, the shift-four domain, and the central band. -/
theorem interiorEvenLowerHalfLC_of_regions
    (hfinite : FiniteInteriorLC) (hmoderate : ModerateInteriorLC)
    (hsmall : SmallInteriorLC) (hcentral : CentralConcreteBand.fullReplay = true) :
    InteriorEvenLowerHalfLC := by
  intro m hm k hk hki
  by_cases hrow : m < 2048
  · exact TerminalCutAudit.finite_interior_of_cut hfinite (central_lc_of_replay hcentral)
      m k hm hrow hk hki
  have hm' : 2048 ≤ m := by omega
  by_cases hedge : k ≤ 99
  · exact CompositionActualEdge.source_edge m k hm' (by omega) hedge
  have hk' : 100 ≤ k := by omega
  by_cases houter : (k : ℝ) ≤ ExactSaddleOverlap.saddle m 4 128
  · rcases ThreeDomainCoverage.three_outer_covers m hm' (k : ℝ) (by exact_mod_cast hk')
      houter with ⟨z, hz, hzu, hcount, hshift⟩ | ⟨z, hz, hzu, hshift⟩ |
        ⟨N, hN, hNu, hshift⟩
    · exact LiteralLargeShiftLC.actual_large_shift_lc m k z hm' hz hzu hcount
        (by omega) hshift.symm
    · exact hmoderate m k z hm' hk' hki hz hzu
        (hshift.symm.trans (by simpa only [Nat.add_zero] using moderateShift_eq_refMean m 0 z))
    · exact small_lc_of_count hsmall m k hm' hk' hki N hN hNu hshift
  · exact central_lc_of_replay hcentral m k (by omega) (by omega)
      ((ShiftFourCoverage.central_join m (by omega)).le.trans (le_of_not_ge houter))
      (by exact_mod_cast (show k ≤ BinaryResearch.center (2 * m) by omega))

theorem revisedConjecture7_of_regions
    (hfinite : FiniteInteriorLC) (hmoderate : ModerateInteriorLC)
    (hsmall : SmallInteriorLC) (hcentral : CentralConcreteBand.fullReplay = true) :
    BBFM.RevisedConjecture7 :=
  revisedConjecture7_of_interiorEvenLowerHalfLC
    (interiorEvenLowerHalfLC_of_regions hfinite hmoderate hsmall hcentral)

end Swarm.BBFM7.FinalCoverageAssembly

#print axioms Swarm.BBFM7.FinalCoverageAssembly.interiorEvenLowerHalfLC_of_regions
#print axioms Swarm.BBFM7.FinalCoverageAssembly.revisedConjecture7_of_regions
