import Swarm.Contributions.BBFM7LargeShiftCellMatch
import Swarm.Contributions.BBFM7AdaptivePolarScalarNormalize
import Swarm.Contributions.BBFM7TwoLayerSignedPolar
import Swarm.Contributions.BBFM7LiteralPolarIntegral

/-! Terminal large-shift region candidate. All input inequalities are
the literal physical hypotheses, on the original numB polynomial.
The named intermediate facts are supplied by existing proof modules. -/
open Polynomial Finset Set
namespace Swarm.BBFM7.LiteralLargeShiftLC
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section

private theorem two_layer_reserve_lower (i : Fin 10) (m : ℕ) (z : ℝ)
    (hm : 2048≤m) (hz : 0≤z)
    (hl : (AdaptiveDeterministicBudget.cellLo i.val:ℝ)≤z)
    (hu : z≤(AdaptiveDeterministicBudget.cellHi i.val:ℝ)) :
    ((m:ℝ)*z)*((AdaptivePolarScalar.data i).r:ℝ)≤
      2*TwoLayerPolarDamping.reserveCoeff m z := by
  let c := AdaptivePolarScalar.data i
  have hc := LargeShiftCellMatch.matches i
  have h0 := (AdaptiveDeterministicBudget.cell_ratio_cast i z hl hu
    (AdaptiveDeterministicBudget.W 0)).1
  have h4 := (AdaptiveDeterministicBudget.cell_ratio_cast i z hl hu
    (AdaptiveDeterministicBudget.W 2)).1
  have hv0 : z*(AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 0):ℝ)≤
      TwoLayerPolarDamping.v z := by
    have he := AdaptiveDeterministicBudget.variance_ratio z hz
      (AdaptiveDeterministicBudget.W 0) (by norm_num [AdaptiveDeterministicBudget.W])
    rw [show z^AdaptiveDeterministicBudget.W 0=z by norm_num [AdaptiveDeterministicBudget.W]] at he
    exact (mul_le_mul_of_nonneg_left h0 hz).trans he.symm.le
  have hv4 : z*(AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 2):ℝ)≤
      TwoLayerPolarDamping.v ((z^2)^2) := by
    have he := AdaptiveDeterministicBudget.variance_ratio z hz
      (AdaptiveDeterministicBudget.W 2) (by norm_num [AdaptiveDeterministicBudget.W])
    rw [show AdaptiveDeterministicBudget.W 2=4 by norm_num [AdaptiveDeterministicBudget.W],
      show z^4=(z^2)^2 by ring] at he
    exact (mul_le_mul_of_nonneg_left h4 hz).trans he.symm.le
  have hmR : (2048:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hfN : m≤2*(m/2)+1 := by omega
  have hfR : (m:ℝ)≤2*((m/2:ℕ):ℝ)+1 := by exact_mod_cast hfN
  have hf : (m:ℝ)*(1-(2:ℝ)/2048)/2≤((m/2:ℕ):ℝ) := by
    linarith only [hmR,hfR]
  have hf0 : 0≤(m:ℝ)*(1-(2:ℝ)/2048)/2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num)
  have hroot := mul_le_mul_of_nonneg_left hv0
    (show 0≤(191/192:ℝ)*(m:ℝ) by positivity)
  have hchild := (mul_le_mul_of_nonneg_left hv4 hf0).trans
    (mul_le_mul_of_nonneg_right hf
      (TwoLayerPolarDamping.v_nonneg ((z^2)^2) (sq_nonneg _)))
  have hchild' := mul_le_mul_of_nonneg_left hchild (show (0:ℝ)≤22/3 by norm_num)
  have hr : (c.r:ℝ)≤
      2*((191/192:ℝ)*(AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 0):ℝ)+
        (11/3:ℝ)*(1-2/2048)*(AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 2):ℝ)) := by
    exact_mod_cast hc.reserve
  calc
    _ ≤ ((m:ℝ)*z)*2*((191/192:ℝ)*(AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 0):ℝ)+
        (11/3:ℝ)*(1-2/2048)*(AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 2):ℝ)) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr (mul_nonneg (Nat.cast_nonneg _) hz)
    _ = 2*((191/192:ℝ)*(m:ℝ)*
        (z*(AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 0):ℝ))+
        (22/3:ℝ)*(((m:ℝ)*(1-2/2048)/2)*
        (z*(AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 2):ℝ)))) := by ring
    _ ≤ _ := by
      unfold TwoLayerPolarDamping.reserveCoeff
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left (add_le_add hroot hchild') (show (0:ℝ)≤2 by norm_num))

private theorem root_rate_lower (i : Fin 10) (m : ℕ) (z : ℝ)
    (hz : 0≤z)
    (hl : (AdaptiveDeterministicBudget.cellLo i.val:ℝ)≤z)
    (hu : z≤(AdaptiveDeterministicBudget.cellHi i.val:ℝ)) :
    ((m:ℝ)*z)*((AdaptivePolarScalar.data i).root:ℝ)≤
      (m:ℝ)*LiteralRootArc.unitVar z := by
  have hc := LargeShiftCellMatch.matches i
  have hr : ((AdaptivePolarScalar.data i).root:ℝ)≤
      (AdaptiveDeterministicBudget.rlo i.val (AdaptiveDeterministicBudget.W 0):ℝ) :=
    by exact_mod_cast hc.root
  have h0 := (AdaptiveDeterministicBudget.cell_ratio_cast i z hl hu
    (AdaptiveDeterministicBudget.W 0)).1
  have hv : z*AdaptiveDeterministicBudget.ratio z (AdaptiveDeterministicBudget.W 0)=
      LiteralRootArc.unitVar z := by
    have he := AdaptiveDeterministicBudget.variance_ratio z hz
      (AdaptiveDeterministicBudget.W 0) (by norm_num [AdaptiveDeterministicBudget.W])
    rw [show z^AdaptiveDeterministicBudget.W 0=z by norm_num [AdaptiveDeterministicBudget.W]] at he
    change TwoLayerPolarDamping.v z = _ at he
    rw [TwoLayerPolarDamping.v_eq z hz] at he
    exact he.symm
  calc
    _ = (m:ℝ)*(z*((AdaptivePolarScalar.data i).root:ℝ)) := by ring
    _ ≤ (m:ℝ)*(z*AdaptiveDeterministicBudget.ratio z (AdaptiveDeterministicBudget.W 0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr.trans h0) hz)
        (Nat.cast_nonneg _)
    _ = _ := by rw [hv]

private theorem cubic_nonneg (dep m : ℕ) (z : ℝ) (hz : 0≤z) (hz1 : z≤1/3) :
    0≤ExactPolar.cubicBudget dep m z (1/4) := by
  have he := ExactPolar.errorList_bounds
    (ExactPolar.actualBits dep m z (fun _ => 0)) (1/4)
    (by norm_num) (ExactPolar.small_actual dep m z (fun _ => 0) hz hz1)
  have hc := ExactPolar.actual_cubic_budget dep m z (1/4) (1/4)
    (fun _ => 0) hz hz1 (by norm_num) le_rfl (by intro i hi; exact Nat.zero_le _)
  norm_num at hc
  linarith only [he.1,he.2,hc]

/-- Original largeShift region, with no numerical acceptance, stochastic
moment, deterministic bound or integral-sign assumption. -/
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
  let dep := Nat.log 2 m+6
  let N := (m:ℝ)*z
  let V := refVariance dep m z
  let J := ExactPolar.cubicBudget dep m z (1/4)
  let Q := ExactPolar.quarticBudget dep m z (1/4)
  let R := TwoLayerPolarDamping.reserveCoeff m z
  let U := (m:ℝ)*LiteralRootArc.unitVar z
  have hmatch := LargeShiftCellMatch.matches i
  have H : AdaptivePolarScalar.Cert c := AdaptivePolarScalar.cert_all i
  have hN0 : 0≤N := mul_nonneg (Nat.cast_nonneg _) hz.le
  have hdl : 6≤dep := by dsimp [dep]; omega
  have hcl : (AdaptiveDeterministicBudget.cellLo i.val:ℝ)≤z := by
    unfold AdaptiveDeterministicBudget.cellLo
    push_cast
    exact hl
  have hcu : z≤(AdaptiveDeterministicBudget.cellHi i.val:ℝ) := by
    unfold AdaptiveDeterministicBudget.cellHi
    push_cast
    exact hu
  have hD : AdaptiveBellmanRounding.D j=(AdaptivePolarScalar.D c:ℝ) := by
    unfold AdaptiveBellmanRounding.D AdaptivePolarScalar.D
    change (BellmanExactBreakpoints.witness j:ℝ)/1000 =
      (((c.witness:ℚ)/1000:ℚ):ℝ)
    have he : c.witness=BellmanExactBreakpoints.witness j := hmatch.witness_eq
    rw [he]
    push_cast
  have hclo : ((c.lo:ℝ)/288)≤z := by
    have he : c.lo=BellmanExactBreakpoints.left j := hmatch.lo_eq
    rw [he]
    exact hl
  have hmR : (2048:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hleft : (2048:ℝ)*(c.lo:ℝ)/288≤N := by
    have h := mul_le_mul hmR hclo
      (show 0≤(c.lo:ℝ)/288 by positivity) (Nat.cast_nonneg m)
    dsimp [N]
    nlinarith only [h]
  have hnQ : (c.n:ℝ)≤max 49 (2048*(c.lo:ℝ)/288) := by exact_mod_cast H.n_floor
  have hn : (c.n:ℝ)≤N := hnQ.trans (max_le hN hleft)
  have hb := AdaptiveDeterministicBudget.actual_same_cell_budgets i dep m z hdl hm hl hu
  have hvl : (c.vl:ℝ)≤(AdaptiveDeterministicBudget.varianceLo i.val:ℝ) :=
    by exact_mod_cast hmatch.vl
  have hvu : (AdaptiveDeterministicBudget.varianceHi i.val:ℝ)≤(c.vu:ℝ) :=
    by exact_mod_cast hmatch.vu
  have hjc : (AdaptiveDeterministicBudget.cubicHi i.val:ℝ)≤(c.j3:ℝ) :=
    by exact_mod_cast hmatch.cubic
  have hqc : (AdaptiveDeterministicBudget.quarticHi i.val:ℝ)≤(c.q4:ℝ) :=
    by exact_mod_cast hmatch.quartic
  have hL : N*(c.vl:ℝ)≤V := (mul_le_mul_of_nonneg_left hvl hN0).trans hb.1
  have hU : V≤N*(c.vu:ℝ) := hb.2.1.trans (mul_le_mul_of_nonneg_left hvu hN0)
  have hJ : J≤N*(c.j3:ℝ) := hb.2.2.1.trans (mul_le_mul_of_nonneg_left hjc hN0)
  have hQ : Q≤N*(c.q4:ℝ) := hb.2.2.2.trans (mul_le_mul_of_nonneg_left hqc hN0)
  have hR : N*(c.r:ℝ)≤2*R := two_layer_reserve_lower i m z hm hz.le hcl hcu
  have hroot : N*(c.root:ℝ)≤U := root_rate_lower i m z hz.le hcl hcu
  have hNorm := AdaptivePolarScalar.normalized i N V J Q R U hn hL hU
    (cubic_nonneg dep m z hz.le hz1) hJ hQ hR hroot
  have hq : 0≤(c.q:ℝ) := by exact_mod_cast H.q_nn
  have h2 : 0≤(c.c2:ℝ) := by exact_mod_cast H.c2_nn
  have h4 : 0≤(c.c4:ℝ) := by exact_mod_cast H.c4_nn
  have h6 : 0≤(c.c6:ℝ) := by exact_mod_cast H.c6_nn
  have hd : 0<(c.d:ℝ) := by exact_mod_cast H.d_pos
  have hdh : 0<(c.dh:ℝ) := by exact_mod_cast H.dh_pos
  have hs0 : 0<(c.s0:ℝ) := by exact_mod_cast H.s0_pos
  have hcut := AdaptivePolarScalar.cell_cutoff i V hNorm.variance_floor
  have hscalar' := AdaptivePolarScalar.cell_margin i V hNorm.variance_floor
  have hscalar : LiteralPolarIntegral.closedTail (c.dh:ℝ) (c.s0:ℝ)+1/50000≤
      LiteralPolarIntegral.lowBudget V (c.q:ℝ) (c.c2:ℝ) (c.c4:ℝ) (c.c6:ℝ) (c.d:ℝ) (c.s0:ℝ) := by
    change AdaptivePolarScalar.closedTail (c.dh:ℝ) (c.s0:ℝ)+1/50000≤
      AdaptivePolarScalar.lowBudget V (c.q:ℝ) (c.c2:ℝ) (c.c4:ℝ) (c.c6:ℝ) (c.d:ℝ) (c.s0:ℝ)
    change AdaptivePolarScalar.closedTail (c.dh:ℝ) (c.s0:ℝ)+1/50000+1/5≤
      AdaptivePolarScalar.lowBudget V (c.q:ℝ) (c.c2:ℝ) (c.c4:ℝ) (c.c6:ℝ) (c.d:ℝ) (c.s0:ℝ) at hscalar'
    linarith only [hscalar']
  have hcomp : ∀ theta ∈ Icc (0:ℝ) (1/4),
      LiteralPolarIntegral.lowComparison (c.q:ℝ) (c.c2:ℝ) (c.c4:ℝ) (c.c6:ℝ)
        (c.d:ℝ) (Real.sqrt V*theta)≤ExactFourier.phase (numB (2*m)) z k theta := by
    intro theta ht
    have hp := hphase theta ht.1 ht.2
    change Real.exp (-(V*theta^2/2+Q*theta^4)) -
      Real.exp (-(R*theta^2))*
        (theta^2/2*((32/31:ℝ)*(AdaptiveBellmanRounding.D j)^2*N)+
          theta*(J*theta^3/6)*((32/31:ℝ)*AdaptiveBellmanRounding.D j*Real.sqrt N)+
          (J*theta^3/6)^2/2*(32/31:ℝ))≤_ at hp
    rw [hD] at hp
    rw [TwoLayerSignedPolar.normalize_signed_payment V Q J R
      ((32/31:ℝ)*(AdaptivePolarScalar.D c:ℝ)^2*N)
      ((32/31:ℝ)*(AdaptivePolarScalar.D c:ℝ)*Real.sqrt N)
      (32/31) theta hNorm.variance_pos] at hp
    have hp' : AdaptivePolarScalar.lowComparison (Q/V^2)
        ((32/31:ℝ)*(AdaptivePolarScalar.D c:ℝ)^2*N/(2*V))
        (J*((32/31:ℝ)*(AdaptivePolarScalar.D c:ℝ)*Real.sqrt N)/(6*V^2))
        (J^2*(32/31:ℝ)/(72*V^3)) (R/V) (Real.sqrt V*theta)≤
          ExactFourier.phase (numB (2*m)) z k theta := hp
    change AdaptivePolarScalar.lowComparison (c.q:ℝ) (c.c2:ℝ) (c.c4:ℝ)
      (c.c6:ℝ) (c.d:ℝ) (Real.sqrt V*theta)≤_
    exact (AdaptivePolarScalar.comparison_mono _ _ _ _ _ _ _ _ _ _ _
      hNorm.quartic hNorm.square hNorm.mixed hNorm.cubic hNorm.damping h2 h4 h6).trans hp'
  exact LiteralPolarIntegral.source_lc_of_polar_scalar m k z V
    (c.q:ℝ) (c.c2:ℝ) (c.c4:ℝ) (c.c6:ℝ) (c.d:ℝ) (c.dh:ℝ) (c.s0:ℝ)
    hz hz1 hN hk hNorm.variance_pos hNorm.variance_upper hq h2 h4 h6 hd hdh hs0
    hcut hNorm.middle hcomp hscalar

end
end Swarm.BBFM7.LiteralLargeShiftLC

#print axioms Swarm.BBFM7.LiteralLargeShiftLC.actual_large_shift_lc
