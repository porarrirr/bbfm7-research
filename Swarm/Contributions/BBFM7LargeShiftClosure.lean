import Swarm.Contributions.BBFM7AdaptiveScalarCapIdentity
import Swarm.Contributions.BBFM7TwoLayerSignedPolar
import Swarm.Contributions.BBFM7LiteralPolarIntegral

/-! Full large-shift source endpoint, using the very same cell for every
moment, deterministic bound, damping rate, and scalar certificate. -/
open Polynomial Finset Set
namespace Swarm.BBFM7.LargeShiftClosure
open AdaptiveScalarSoundness AdaptiveScalarCapIdentity
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ExactPolar
noncomputable section
set_option maxHeartbeats 2000000

private lemma physical_count (j m : ℕ) (z : ℝ) (hm : 2048≤m)
    (hz : 0≤z) (hl : (BellmanExactBreakpoints.left j:ℝ)/288≤z)
    (hN : 49≤(m:ℝ)*z) :
    (BellmanExactBreakpoints.baseNum j:ℝ)/288≤(m:ℝ)*z := by
  have hmR : (2048:ℝ)≤m := by exact_mod_cast hm
  have h1 := mul_le_mul_of_nonneg_right hmR hz
  have h2 := (div_le_iff₀ (by norm_num : (0:ℝ)<288)).1 hl
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤2048)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<288)).2
  unfold BellmanExactBreakpoints.baseNum
  rw [Nat.cast_max]
  push_cast
  apply max_le
  · linarith only [hN]
  · nlinarith only [h1,h3]

private lemma cubic_nonneg (d m : ℕ) (z : ℝ) (hz : 0≤z) (hz1 : z≤1/3) :
    0≤ExactPolar.cubicBudget d m z (1/4) := by
  unfold ExactPolar.cubicBudget
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (Nat.cast_nonneg _)
  unfold ExactPolar.cubicGroup
  apply le_trans _ (le_max_left _ _)
  have hu := ExactPolar.levelTilt_small i z hz hz1
  have hp := ExactPolar.probability_quarter _ hu.1 hu.2
  unfold ExactPolar.cubicCoeff
  apply mul_nonneg (by norm_num)
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (ExactPolar.variance_cap _ hp.1 hp.2).1
      (by linarith only [hp.2])) (by positivity)
  · exact (ExactPolar.denominator_pos _ _ hp.1 hp.2).le

/-- This is the requested literal source LC endpoint, with only the
physical hypotheses, and no supplied acceptance Boolean or extra premise. -/
theorem actual_large_shift_lc (m k : ℕ) (z : ℝ)
    (hm : 2048≤m) (hz : 0<z) (hz1 : z≤1/3)
    (hN : 49≤(m:ℝ)*z) (hk : 1≤k)
    (hshift : (k:ℝ)=OuterEndpoints.largeShift m z) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k^2 := by
  obtain ⟨j,hj,hl,hu,hphase⟩ :=
    TwoLayerSignedPolar.actual_large_shift_low_phase m k z hm hz hz1 hN hshift
  let i : Fin 10 := ⟨j,hj⟩
  let c := data i
  let a := caps i
  let n := Nat.log 2 m+6
  let N := (m:ℝ)*z
  let V := refVariance n m z
  let C := ExactPolar.cubicBudget n m z (1/4)
  let Q := ExactPolar.quarticBudget n m z (1/4)
  let R := TwoLayerPolarDamping.reserveCoeff m z
  let B := (m:ℝ)*LiteralRootArc.unitVar z
  have hcap := cap_match i
  have hphys := physical_cert i
  change CapMatch i at hcap
  have hNmin : a.n≤N := by
    rw [← hcap.count]
    exact physical_count j m z hm hz.le hl hN
  have hbud := AdaptiveDeterministicBudget.actual_same_cell_budgets i n m z
    (by dsimp [n]; omega) hm hl hu
  rw [hcap.vl,hcap.vu,hcap.J,hcap.Q] at hbud
  have hVL : a.vl*N≤V := by
    dsimp [a,N,V]
    nlinarith only [hbud.1]
  have hVU : V≤a.vu*N := by dsimp [a,N,V]; nlinarith only [hbud.2.1]
  have hC : C≤a.J*N := by dsimp [a,N,C]; nlinarith only [hbud.2.2.1]
  have hQ : Q≤a.Q*N := by dsimp [a,N,Q]; nlinarith only [hbud.2.2.2]
  have hC0 : 0≤C := cubic_nonneg n m z hz.le hz1
  have hRes := AdaptiveTwoLayerReserve.actual_reserve_lower j m z hj hm hz hl hu
  have hresId : reserve a = AdaptiveTwoLayerReserve.twoLayerLower j/2 := by
    unfold reserve AdaptiveTwoLayerReserve.twoLayerLower
    change (191/192:ℝ)*(caps i).root+(11/3)*(1-2/2048)*(caps i).child=_
    rw [← hcap.root,← hcap.child]
    ring
  have hR : reserve a*N≤R := by
    rw [hresId]
    dsimp [N,R]
    nlinarith only [hRes]
  have hRoot : a.root*z≤LiteralRootArc.unitVar z := by
    have hr0 : 0≤AdaptiveTwoLayerReserve.rootLower j := by
      unfold AdaptiveTwoLayerReserve.rootLower
      positivity
    have hr := AdaptiveTwoLayerReserve.root_guard j hj
    change AdaptiveTwoLayerReserve.rootLower j*(1+(BellmanExactBreakpoints.right j:ℝ)/288)^2≤1 at hr
    have hd := pow_le_pow_left₀ (show 0≤1+z by positivity)
      (show 1+z≤1+(BellmanExactBreakpoints.right j:ℝ)/288 by linarith only [hu]) 2
    have h := (mul_le_mul_of_nonneg_left hd hr0).trans hr
    unfold LiteralRootArc.unitVar
    apply (le_div_iff₀ (show 0<(1+z)^2 by positivity)).2
    change (caps i).root*z*(1+z)^2≤z
    rw [← hcap.root]
    calc
      _ = z*(AdaptiveTwoLayerReserve.rootLower j*(1+z)^2) := by ring
      _ ≤ z*1 := mul_le_mul_of_nonneg_left h hz.le
      _ = _ := mul_one _
  have hB : a.root*N≤B := by
    dsimp [N,B]
    have h := mul_le_mul_of_nonneg_left hRoot (show 0≤(m:ℝ) by positivity)
    nlinarith only [h]
  obtain ⟨hV,hV5,hV0,hq,hc2,hc4,hc6,hdec,hmid⟩ :=
    normalize_physical i N V C Q R B hNmin hVL hVU hC0 hC hQ hR hB
  obtain ⟨hcut,hscalar⟩ := physical_scalar_margin i N V hNmin hVL
  have hCert := cert_all i
  change Cert c at hCert
  obtain ⟨_,hd,hdh,hs0,hq0,hc20,hc40,hc60,_⟩ := hCert
  have hLow (theta : ℝ) (ht : theta∈Icc (0:ℝ) (1/4)) :
      LiteralPolarIntegral.lowComparison c.q c.c2 c.c4 c.c6 c.d (Real.sqrt V*theta) ≤
        ExactFourier.phase (numB (2*m)) z k theta := by
    let s := Real.sqrt V*theta
    have hp := hphase theta ht.1 ht.2
    change Real.exp (-(V*theta^2/2+Q*theta^4)) -
      Real.exp (-(R*theta^2))*
      (theta^2/2*((32/31:ℝ)*(AdaptiveBellmanRounding.D j)^2*N)+
        theta*(C*theta^3/6)*((32/31:ℝ)*AdaptiveBellmanRounding.D j*Real.sqrt N)+
        (C*theta^3/6)^2/2*(32/31:ℝ)) ≤ _ at hp
    rw [hcap.D] at hp
    rw [TwoLayerSignedPolar.normalize_signed_payment V Q C R
      ((32/31:ℝ)*(D i)^2*N) ((32/31:ℝ)*D i*Real.sqrt N) (32/31) theta hV] at hp
    change Real.exp (-s^2/2-(Q/V^2)*s^4)-
      Real.exp (-(R/V)*s^2)*
      ((((32/31:ℝ)*(D i)^2*N)/(2*V))*s^2+
        (C*((32/31:ℝ)*D i*Real.sqrt N)/(6*V^2))*s^4+
        (C^2*(32/31:ℝ)/(72*V^3))*s^6) ≤ _ at hp
    have hs0' : 0≤s := mul_nonneg (Real.sqrt_nonneg _) ht.1
    have hmexp : Real.exp (-s^2/2-c.q*s^4)≤Real.exp (-s^2/2-(Q/V^2)*s^4) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hq (pow_nonneg hs0' 4)]
    have hrate : c.d≤R/V := (le_div_iff₀ hV).2 hdec
    have he : Real.exp (-(R/V)*s^2)≤Real.exp (-c.d*s^2) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hrate (sq_nonneg s)]
    have hpay := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hc2 (sq_nonneg s))
        (mul_le_mul_of_nonneg_right hc4 (pow_nonneg hs0' 4)))
      (mul_le_mul_of_nonneg_right hc6 (pow_nonneg hs0' 6))
    have hpay0 : 0≤c.c2*s^2+c.c4*s^4+c.c6*s^6 :=
      add_nonneg (add_nonneg (mul_nonneg hc20 (sq_nonneg s))
        (mul_nonneg hc40 (pow_nonneg hs0' 4))) (mul_nonneg hc60 (pow_nonneg hs0' 6))
    have hpay' := (mul_le_mul_of_nonneg_left hpay (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right he hpay0)
    exact (sub_le_sub hmexp hpay').trans hp
  apply LiteralPolarIntegral.source_lc_of_polar_scalar m k z V
    c.q c.c2 c.c4 c.c6 c.d c.dh c.s0 hz hz1 hN hk hV hV5
    hq0 hc20 hc40 hc60 hd hdh hs0 hcut hmid hLow
  change closedTail c.dh c.s0+1/50000≤lowBudget V c.q c.c2 c.c4 c.c6 c.d c.s0
  linarith only [hscalar]

end
end Swarm.BBFM7.LargeShiftClosure

#print axioms Swarm.BBFM7.LargeShiftClosure.actual_large_shift_lc
