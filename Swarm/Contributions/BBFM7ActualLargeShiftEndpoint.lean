import Swarm.Contributions.BBFM7AdaptivePolarScalarNormalize
import Swarm.Contributions.BBFM7AdaptiveDeterministicSource
import Swarm.Contributions.BBFM7AdaptiveTwoLayerReserve
import Swarm.Contributions.BBFM7TwoLayerSignedPolar
import Swarm.Contributions.BBFM7LiteralPolarIntegral

/-! Literal large-shift LC. The cell supplied by the actual weighted
moment proof is used for every deterministic cost, both arc rates, and
the closed scalar guard. No acceptance Boolean or Fourier premise
is part of the final theorem. -/
open Polynomial Finset BinaryResearch MeasureTheory Set
namespace Swarm.BBFM7.ActualLargeShiftEndpoint

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ExactPolar

noncomputable section

open AdaptivePolarScalar in
structure CapsMatch (i : Fin 10) : Prop where
  lo_eq : (data i).lo = BellmanExactBreakpoints.left i.val
  hi_eq : (data i).hi = BellmanExactBreakpoints.right i.val
  witness_eq : (data i).witness = BellmanExactBreakpoints.witness i.val
  variance_lo : (data i).vl ≤ AdaptiveDeterministicBudget.varianceLo i.val
  variance_hi : AdaptiveDeterministicBudget.varianceHi i.val ≤ (data i).vu
  cubic_hi : AdaptiveDeterministicBudget.cubicHi i.val ≤ (data i).j3
  quartic_hi : AdaptiveDeterministicBudget.quarticHi i.val ≤ (data i).q4
  reserve_lo : ((data i).r:ℝ) ≤ AdaptiveTwoLayerReserve.twoLayerLower i.val
  root_lo : ((data i).root:ℝ) ≤ AdaptiveTwoLayerReserve.rootLower i.val

/-! Closed table correspondence. In particular the directed scalar
table cannot silently use a different tilt mesh, count, or moment
witness from the literal source theorems. Each aggregate comparison
is a separate rational kernel check. -/
private theorem caps0 : CapsMatch 0 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps1 : CapsMatch 1 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps2 : CapsMatch 2 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps3 : CapsMatch 3 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps4 : CapsMatch 4 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps5 : CapsMatch 5 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps6 : CapsMatch 6 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps7 : CapsMatch 7 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps8 : CapsMatch 8 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

private theorem caps9 : CapsMatch 9 := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.twoLayerLower, AdaptiveTwoLayerReserve.rootLower,
      AdaptiveTwoLayerReserve.childLower, AdaptiveTwoLayerReserve.rootDigits,
      AdaptiveTwoLayerReserve.childDigits]
  · norm_num [AdaptivePolarScalar.data, AdaptivePolarScalar.mkCell, AdaptivePolarScalar.scale,
      AdaptiveTwoLayerReserve.rootLower, AdaptiveTwoLayerReserve.rootDigits]

theorem caps_match (i : Fin 10) : CapsMatch i := by
  fin_cases i
  · exact caps0
  · exact caps1
  · exact caps2
  · exact caps3
  · exact caps4
  · exact caps5
  · exact caps6
  · exact caps7
  · exact caps8
  · exact caps9

/-- This is the actual deterministic cubic budget, not a free positive
surrogate. Positivity follows from the literal Bernoulli factors. -/
private lemma cubic_nonneg (d m : ℕ) (z : ℝ) (hz : 0≤z) (hu : z≤1/3) :
    0≤cubicBudget d m z (1/4) := by
  unfold cubicBudget
  apply Finset.sum_nonneg
  intro l _
  obtain ⟨ht,ht1⟩ := levelTilt_small l z hz hu
  obtain ⟨hp,hp1⟩ := probability_quarter (levelTilt l z) ht ht1
  have hv := (variance_cap (probability (levelTilt l z)) hp hp1).1
  have hh : 0≤cubicCoeff (probability (levelTilt l z)) ((2:ℝ)^l) (1/4) := by
    unfold cubicCoeff
    exact div_nonneg (mul_nonneg (mul_nonneg hv (by linarith only [hp1])) (by positivity))
      (denominator_pos _ _ hp hp1).le
  apply mul_nonneg (Nat.cast_nonneg _)
  unfold cubicGroup
  exact (mul_nonneg (by norm_num : (0:ℝ)≤2) hh).trans (le_max_left _ _)

/-- Literal source theorem on the full unbounded large-shift domain.
All moment, angular, and scalar bounds are discharged by the imported
source theorems and the closed ten-cell certificates. -/
theorem actual_large_shift_lc (m k : ℕ) (z : ℝ)
    (hm : 2048≤m) (hz : 0<z) (hz1 : z≤1/3)
    (hN : 49≤(m:ℝ)*z) (hk : 1≤k)
    (hshift : (k:ℝ)=OuterEndpoints.largeShift m z) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      (numB (2*m)).coeff k^2 := by
  obtain ⟨j,hj,hl,hu,hphase⟩ :=
    TwoLayerSignedPolar.actual_large_shift_low_phase m k z hm hz hz1 hN hshift
  let i : Fin 10 := ⟨j,hj⟩
  let c := AdaptivePolarScalar.data i
  let depth := Nat.log 2 m+6
  let N := (m:ℝ)*z
  let V := refVariance depth m z
  let J := cubicBudget depth m z (1/4)
  let Q := quarticBudget depth m z (1/4)
  let R := TwoLayerPolarDamping.reserveCoeff m z
  have hc : AdaptivePolarScalar.Cert c := AdaptivePolarScalar.cert_all i
  have hmatch : CapsMatch i := caps_match i
  have hNp : 0≤N := by dsimp [N]; linarith only [hN]
  have hmd : 6≤depth := by dsimp [depth]; omega
  have hcaps := AdaptiveDeterministicBudget.actual_same_cell_budgets i depth m z hmd hm hl hu
  have hlo : (c.lo:ℝ)/288≤z := by
    change ((AdaptivePolarScalar.data i).lo:ℝ)/288≤z
    rw [hmatch.lo_eq]
    exact hl
  have hmR : (2048:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hml : (2048:ℝ)*(c.lo:ℝ)/288≤N := by
    have h := mul_le_mul hmR hlo (by positivity : 0≤(c.lo:ℝ)/288)
      (Nat.cast_nonneg m)
    dsimp [N]
    linarith only [h]
  have hNlo : (c.n:ℝ)≤N := by
    have h : (c.n:ℝ)≤max 49 (2048*(c.lo:ℝ)/288) := by
      have h' := Rat.cast_le (K := ℝ).mpr hc.n_floor
      push_cast at h'
      exact h'
    exact h.trans (max_le (show 49≤N from hN) hml)
  have hL : N*(c.vl:ℝ)≤V := by
    have h : (c.vl:ℝ)≤(AdaptiveDeterministicBudget.varianceLo j:ℝ) := by
      exact_mod_cast hmatch.variance_lo
    exact (mul_le_mul_of_nonneg_left h hNp).trans hcaps.1
  have hU : V≤N*(c.vu:ℝ) := by
    have h : (AdaptiveDeterministicBudget.varianceHi j:ℝ)≤(c.vu:ℝ) := by
      exact_mod_cast hmatch.variance_hi
    exact hcaps.2.1.trans (mul_le_mul_of_nonneg_left h hNp)
  have hJ0 : 0≤J := cubic_nonneg depth m z hz.le hz1
  have hJ : J≤N*(c.j3:ℝ) := by
    have h : (AdaptiveDeterministicBudget.cubicHi j:ℝ)≤(c.j3:ℝ) := by
      exact_mod_cast hmatch.cubic_hi
    exact hcaps.2.2.1.trans (mul_le_mul_of_nonneg_left h hNp)
  have hQ : Q≤N*(c.q4:ℝ) := by
    have h : (AdaptiveDeterministicBudget.quarticHi j:ℝ)≤(c.q4:ℝ) := by
      exact_mod_cast hmatch.quartic_hi
    exact hcaps.2.2.2.trans (mul_le_mul_of_nonneg_left h hNp)
  have hR : N*(c.r:ℝ)≤2*R := by
    have h : (c.r:ℝ)≤AdaptiveTwoLayerReserve.twoLayerLower j := hmatch.reserve_lo
    exact (mul_le_mul_of_nonneg_left h hNp).trans
      (AdaptiveTwoLayerReserve.actual_reserve_lower j m z hj hm hz hl hu)
  have hroot : N*(c.root:ℝ)≤(m:ℝ)*LiteralRootArc.unitVar z := by
    have hroot0 : 0≤(c.root:ℝ) := by exact_mod_cast hc.root_nn
    have hroot' : (c.root:ℝ)≤AdaptiveTwoLayerReserve.rootLower j := hmatch.root_lo
    have hden : (1+z)^2≤(1+AdaptiveTwoLayerReserve.hi j)^2 :=
      pow_le_pow_left₀ (by positivity) (by
        unfold AdaptiveTwoLayerReserve.hi
        linarith only [hu]) 2
    have hnum : (c.root:ℝ)*(1+z)^2≤1 := calc
      _ ≤ (c.root:ℝ)*(1+AdaptiveTwoLayerReserve.hi j)^2 :=
        mul_le_mul_of_nonneg_left hden hroot0
      _ ≤ AdaptiveTwoLayerReserve.rootLower j*(1+AdaptiveTwoLayerReserve.hi j)^2 :=
        mul_le_mul_of_nonneg_right hroot' (sq_nonneg _)
      _ ≤ _ := AdaptiveTwoLayerReserve.root_guard j hj
    have hsmall : (c.root:ℝ)*z≤LiteralRootArc.unitVar z := by
      unfold LiteralRootArc.unitVar
      apply (le_div_iff₀ (show 0<(1+z)^2 by positivity)).2
      calc
        _ = z*((c.root:ℝ)*(1+z)^2) := by ring
        _ ≤ z*1 := mul_le_mul_of_nonneg_left hnum hz.le
        _ = _ := by ring
    calc
      N*(c.root:ℝ) = (m:ℝ)*((c.root:ℝ)*z) := by dsimp [N]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)
  have hn := AdaptivePolarScalar.normalized i N V J Q R
    ((m:ℝ)*LiteralRootArc.unitVar z) hNlo hL hU hJ0 hJ hQ hR hroot
  have hD : (AdaptivePolarScalar.D c:ℝ)=AdaptiveBellmanRounding.D j := by
    unfold AdaptivePolarScalar.D AdaptiveBellmanRounding.D
    push_cast
    change ((AdaptivePolarScalar.data i).witness:ℝ)/1000 =
      (BellmanExactBreakpoints.witness j:ℝ)/1000
    rw [hmatch.witness_eq]
  have hq : 0≤(c.q:ℝ) := by exact_mod_cast hc.q_nn
  have h2 : 0≤(c.c2:ℝ) := by exact_mod_cast hc.c2_nn
  have h4 : 0≤(c.c4:ℝ) := by exact_mod_cast hc.c4_nn
  have h6 : 0≤(c.c6:ℝ) := by exact_mod_cast hc.c6_nn
  have hd : 0<(c.d:ℝ) := by exact_mod_cast hc.d_pos
  have hdh : 0<(c.dh:ℝ) := by exact_mod_cast hc.dh_pos
  have hs : 0<(c.s0:ℝ) := by exact_mod_cast hc.s0_pos
  have hcut := AdaptivePolarScalar.cell_cutoff i V hn.variance_floor
  have hphase' (theta : ℝ) (ht : theta ∈ Icc (0:ℝ) (1/4)) :
      LiteralPolarIntegral.lowComparison c.q c.c2 c.c4 c.c6 c.d
        (Real.sqrt V*theta)≤ExactFourier.phase (numB (2*m)) z k theta := by
    have h := hphase theta ht.1 ht.2
    change Real.exp (-(V*theta^2/2+Q*theta^4))-
      Real.exp (-(R*theta^2))*
        (theta^2/2*((32/31:ℝ)*(AdaptiveBellmanRounding.D j)^2*N)+
          theta*(J*theta^3/6)*((32/31:ℝ)*AdaptiveBellmanRounding.D j*Real.sqrt N)+
          (J*theta^3/6)^2/2*(32/31:ℝ))≤_ at h
    rw [←hD] at h
    rw [TwoLayerSignedPolar.normalize_signed_payment V Q J R
      ((32/31:ℝ)*(AdaptivePolarScalar.D c:ℝ)^2*N)
      ((32/31:ℝ)*(AdaptivePolarScalar.D c:ℝ)*Real.sqrt N) (32/31) theta hn.variance_pos] at h
    change AdaptivePolarScalar.lowComparison (Q/V^2)
      ((32/31:ℝ)*(AdaptivePolarScalar.D c:ℝ)^2*N/(2*V))
      (J*((32/31:ℝ)*(AdaptivePolarScalar.D c:ℝ)*Real.sqrt N)/(6*V^2))
      (J^2*(32/31:ℝ)/(72*V^3)) (R/V) (Real.sqrt V*theta)≤_ at h
    have hh := AdaptivePolarScalar.comparison_mono _ _ _ _ _ _ _ _ _ _
      (Real.sqrt V*theta) hn.quartic hn.square hn.mixed hn.cubic hn.damping h2 h4 h6
    exact hh.trans h
  have hscalar := AdaptivePolarScalar.cell_margin i V hn.variance_floor
  change LiteralPolarIntegral.closedTail c.dh c.s0+1/50000+1/5≤
    LiteralPolarIntegral.lowBudget V c.q c.c2 c.c4 c.c6 c.d c.s0 at hscalar
  exact LiteralPolarIntegral.source_lc_of_polar_scalar m k z V
    c.q c.c2 c.c4 c.c6 c.d c.dh c.s0 hz hz1 hN hk hn.variance_pos
    hn.variance_upper hq h2 h4 h6 hd hdh hs hcut hn.middle hphase'
    (by linarith only [hscalar])

end
end Swarm.BBFM7.ActualLargeShiftEndpoint

#print axioms Swarm.BBFM7.ActualLargeShiftEndpoint.actual_large_shift_lc
