import Swarm.Contributions.BBFM7TerminalCutAudit

/-! Terminal dependency contract, with every outstanding source obligation
explicit. This is not the registered terminal theorem. -/

namespace Swarm.BBFM7.TerminalCutAudit
open ExactSaddleOverlap
open Swarm.BBFM7Structural

theorem shift_four_parameter (m : ℕ) (N : ℝ)
    (hm : 0 < m) (hN : 128 ≤ N) (hNhi : N ≤ (m:ℝ)/8) :
    let lam := N/(m:ℝ)
    0 < lam ∧ lam ≤ 1/8 ∧ (m:ℝ)*lam = N ∧
      saddle m 4 N = OuterEndpoints.meanL m lam - 4/lam := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hN0 : 0 < N := by linarith
  dsimp
  refine ⟨div_pos hN0 hmR, (div_le_iff₀ hmR).2 (by linarith), ?_, ?_⟩
  · field_simp [hmR.ne']
  · rw [ShiftFourCoverage.meanL_at_count]
    unfold saddle
    field_simp [hmR.ne',hN0.ne']

/-- Split at the exact endpoint of #410, and no gap at N=100000.
The mean here is the coverage mean, so a consumer of #410 must prove
its definitional/sum identity with CenteredBits.refMean. -/
theorem small_of_two
    (hfinite : ∀ m k : ℕ, 2048 ≤ m → 1 ≤ k → ∀ lam : ℝ,
      0 < lam → lam ≤ 1/8 → 128 ≤ (m:ℝ)*lam → (m:ℝ)*lam < 100000 →
      (k:ℝ) = OuterEndpoints.meanL m lam - 4/lam →
      CoefficientLC (numB (2*m)) k)
    (houter : ∀ m k : ℕ, 2048 ≤ m → 1 ≤ k → ∀ lam : ℝ,
      0 < lam → lam ≤ 1/8 → 100000 ≤ (m:ℝ)*lam →
      (k:ℝ) = OuterEndpoints.meanL m lam - 4/lam →
      CoefficientLC (numB (2*m)) k)
    (m k : ℕ) (hm : 2048 ≤ m) (hk : 1 ≤ k)
    (N : ℝ) (hN : 128 ≤ N) (hNhi : N ≤ (m:ℝ)/8)
    (he : saddle m 4 N = (k:ℝ)) :
    CoefficientLC (numB (2*m)) k := by
  obtain ⟨hp,hu,hprod,heq⟩ := shift_four_parameter m N (by omega) hN hNhi
  have hs : (k:ℝ) = OuterEndpoints.meanL m (N/(m:ℝ)) - 4/(N/(m:ℝ)) :=
    he.symm.trans heq
  by_cases h : N < 100000
  · exact hfinite m k hm hk _ hp hu (by rw [hprod]; exact hN)
      (by rw [hprod]; exact h) hs
  · exact houter m k hm hk _ hp hu (by rw [hprod]; linarith) hs

/-- The final implication, explicitly conditional on literal source
LC for the five regions and the reduced finite base. No independence,
previous-row LC, or additional coefficient positivity is assumed. -/
theorem conjecture_of_reduced_regions
    (hbase : ∀ m k : ℕ, 3 ≤ m → m < 2048 → 2 ≤ k →
      k+1 < BinaryResearch.center (2*m) →
      (m < 512 ∨ k < finiteCut m) → CoefficientLC (numB (2*m)) k)
    (hedge : ∀ m k : ℕ, 2048 ≤ m → 1 ≤ k → k ≤ 99 →
      CoefficientLC (numB (2*m)) k)
    (hlarge : ∀ m k : ℕ, 2048 ≤ m → 1 ≤ k → ∀ z : ℝ,
      0 < z → z ≤ 1/3 → 49 ≤ (m:ℝ)*z →
      OuterEndpoints.largeShift m z = (k:ℝ) → CoefficientLC (numB (2*m)) k)
    (hmoderate : ∀ m k : ℕ, 2048 ≤ m → 1 ≤ k → ∀ z : ℝ,
      1/3 ≤ z → z ≤ 8/9 →
      OuterEndpoints.moderateShift m z = (k:ℝ) → CoefficientLC (numB (2*m)) k)
    (hsmall : ∀ m k : ℕ, 2048 ≤ m → 1 ≤ k → ∀ N : ℝ,
      128 ≤ N → N ≤ (m:ℝ)/8 → saddle m 4 N = (k:ℝ) →
      CoefficientLC (numB (2*m)) k)
    (hcentral : ∀ m k : ℕ, 512 ≤ m → 1 ≤ k →
      CentralIntervalChain.fineMean m (Nat.log 2 m+1)
        (Real.exp (-(128/(m:ℝ)))) - 5*(m:ℝ)/128 ≤ (k:ℝ) →
      (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ) → CoefficientLC (numB (2*m)) k) :
    BBFM.RevisedConjecture7 := by
  apply revisedConjecture7_of_interiorEvenLowerHalfLC
  intro m hm k hk hki
  by_cases hrow : m < 2048
  · exact finite_interior_of_cut hbase hcentral m k hm hrow hk hki
  have hrow' : 2048 ≤ m := by omega
  rcases ThreeDomainCoverage.integer_partition m hrow' k with he | hl | hm' | hs | hc
  · exact hedge m k hrow' (by omega) he
  · obtain ⟨z,hz,hzu,hN,hzEq⟩ := hl
    exact hlarge m k hrow' (by omega) z hz hzu hN hzEq
  · obtain ⟨z,hz,hzu,hzEq⟩ := hm'
    exact hmoderate m k hrow' (by omega) z hz hzu hzEq
  · obtain ⟨N,hN,hNu,hNEq⟩ := hs
    exact hsmall m k hrow' (by omega) N hN hNu hNEq
  · exact hcentral m k (by omega) (by omega) hc
      (by exact_mod_cast (show k ≤ BinaryResearch.center (2*m) by omega))

end Swarm.BBFM7.TerminalCutAudit

#print axioms Swarm.BBFM7.TerminalCutAudit.conjecture_of_reduced_regions
