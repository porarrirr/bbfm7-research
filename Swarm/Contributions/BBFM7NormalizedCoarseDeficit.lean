import Swarm.Contributions.BBFM7FiniteMeanCompletion
import Swarm.Contributions.BBFM7FiniteCarryResidual

/-! The four normalized coarse-level bounds in DirectedScalarReplay
are consequences of the actual marginal moment and finite capacity
under jointExpect. In particular no independent-lag tail estimate
and no infinite-geometric comparator is needed for the coarse part. -/

namespace Swarm.BBFM7.NormalizedCoarseDeficit

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open SourcePathKernel.AllTiltDisplacement
open SourceDeficitPayment FiniteCarryResidual ExcessDecoder
open OuterDependentMoments
open RetainedFourier.GoodPath

noncomputable section

private lemma le_of_sq {x y : ℝ} (_hx : 0≤x) (hy : 0≤y) (h : x^2≤y^2) : x≤y := by
  by_contra! hbad
  have hp := mul_pos (sub_pos.mpr hbad) (show 0<x+y by linarith)
  nlinarith only [h,hp]

def fourBounds (q a p t N C y : ℝ) : Prop :=
  q≤2*t*C/Real.sqrt N ∧ q≤3*Real.sqrt (t*y) ∧
  q≤a*C/(p*Real.sqrt N) ∧ q≤a*Real.sqrt (C/(p*t))

/-- Algebraic reduction of the capacity/moment estimates to exactly
the four bounds entering coarseNorm. -/
theorem four_bounds (q a p t N C y : ℝ)
    (hq : 0≤q) (ha : 0≤a) (hp : 0<p) (ht : 0<t) (hN : 0<N)
    (hC : 0≤C) (hy : p≤y) (ha' : a≤2*t*p)
    (hqC : q≤C) (hq2 : q^2≤p*N/t*C)
    (hq3 : q^2≤p*N/t*(3/2)) :
    fourBounds (a/p*q/Real.sqrt N) a p t N C y := by
  have hN' := Real.sqrt_pos.2 hN
  have hy0 : 0≤y := hp.le.trans hy
  have hA : 0≤a/p := div_nonneg ha hp.le
  have hA2 : a/p≤2*t := (div_le_iff₀ hp).2 ha'
  let w := q/Real.sqrt N
  have hw : 0≤w := div_nonneg hq hN'.le
  have hw2 : w^2≤p*C/t := by
    dsimp [w]
    rw [div_pow,Real.sq_sqrt hN.le]
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ p*N/t*C := hq2
      _ = p*C/t*N := by ring
  have hw3 : w^2≤p*(3/2)/t := by
    dsimp [w]
    rw [div_pow,Real.sq_sqrt hN.le]
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ p*N/t*(3/2) := hq3
      _ = p*(3/2)/t*N := by ring
  have htwo : 2*t*w≤3*Real.sqrt (t*y) := by
    apply le_of_sq (by positivity) (by positivity)
    calc
      (2*t*w)^2 = (2*t)^2*w^2 := by ring
      _ ≤ (2*t)^2*(p*(3/2)/t) := mul_le_mul_of_nonneg_left hw3 (sq_nonneg _)
      _ = 6*t*p := by
        field_simp [ne_of_gt ht]
        ring
      _ ≤ 9*(t*y) := by
        nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hy),mul_nonneg ht.le hy0]
      _ = (3*Real.sqrt (t*y))^2 := by
        rw [mul_pow,Real.sq_sqrt (mul_nonneg ht.le hy0)]
        ring
  have hfour : a/p*w≤a*Real.sqrt (C/(p*t)) := by
    have hCpt := div_nonneg hC (mul_nonneg hp.le ht.le)
    apply le_of_sq (mul_nonneg hA hw) (mul_nonneg ha (Real.sqrt_nonneg _))
    calc
      (a/p*w)^2 = (a/p)^2*w^2 := by ring
      _ ≤ (a/p)^2*(p*C/t) := mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
      _ = a^2*(C/(p*t)) := by field_simp [ne_of_gt hp,ne_of_gt ht]
      _ = (a*Real.sqrt (C/(p*t)))^2 := by rw [mul_pow,Real.sq_sqrt hCpt]
  unfold fourBounds
  have hprod : a/p*q≤2*t*C := mul_le_mul hA2 hqC hq (by positivity)
  have hfirst := div_le_div_of_nonneg_right hprod hN'.le
  have hthird := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqC hA) hN'.le
  have hrew : a/p*q/Real.sqrt N=a/p*w := by dsimp [w]; ring
  refine ⟨hfirst,?_,?_,?_⟩
  · rw [hrew]
    exact (mul_le_mul_of_nonneg_right hA2 hw).trans htwo
  · calc
      _ ≤ a/p*C/Real.sqrt N := hthird
      _ = a*C/(p*Real.sqrt N) := by ring
  · rw [hrew]
    exact hfour

def coarseC (t : ℝ) : ℝ :=
  min (7/4) (7/8+(45/32)*Real.exp (-t/2)+(1/2)*Real.exp (-t))

/-- Literal source normalized coarse payments. The first component
uses the second moment, the second uses the improved first-moment
constant min(C,3/2). Both retain the actual dependent law. -/
theorem actual_coarse_layer_bounds (D m i : ℕ) (lam : ℝ)
    (hl : 0<lam) (hm : 0<m) (hi : i<D) :
    let z := Real.exp (-lam)
    let t := lam*(2:ℝ)^i
    let N := (m:ℝ)*lam
    let p := SmallTilt.prob (levelTilt i z)
    let a := lossCoeff lam z i
    fourBounds (actualNorm D m z (fun l => a*(l i:ℝ))/Real.sqrt N)
      a p t N (coarseC t) (Real.exp (-t)) ∧
    fourBounds (jointExpect D m m 0 z (fun l => a*(l i:ℝ))/Real.sqrt N)
      a p t N (min (coarseC t) (3/2)) (Real.exp (-t)) := by
  let z := Real.exp (-lam)
  let t := lam*(2:ℝ)^i
  let N := (m:ℝ)*lam
  let p := SmallTilt.prob (levelTilt i z)
  let a := lossCoeff lam z i
  let f : (ℕ → ℕ) → ℝ := fun l => p*(l i:ℝ)
  let Q := actualNorm D m z f
  let M := jointExpect D m m 0 z f
  let C := coarseC t
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := by
    dsimp [z]
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have ht : 0<t := by dsimp [t]; positivity
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hN : 0<N := mul_pos hmR hl
  have hp : 0<p := SmallTilt.prob_pos _ (tilt_all i z hz hz1).1
  have ha : 0≤a := lossCoeff_nonneg lam z hl.le hz hz1 i
  have hpy : p≤Real.exp (-t) := by
    dsimp [p,z,t]
    rw [tilt_exp,← neg_mul]
    exact prob_le_tilt (Real.exp (-lam*(2:ℝ)^i)) (Real.exp_pos _).le
  have ha' : a≤2*t*p := by
    have hprob : probability (levelTilt i z)=p := rfl
    have hnon := (probability_bounds ((levelTilt i z)^2) (sq_nonneg _)).1
    change lam*(2*(2:ℝ)^i*(probability (levelTilt i z)-
      probability ((levelTilt i z)^2)))≤2*(lam*(2:ℝ)^i)*p
    rw [hprob]
    nlinarith only [mul_nonneg (show 0≤lam*(2*(2:ℝ)^i) by positivity) hnon]
  have hf (l : ℕ → ℕ) : 0≤f l := mul_nonneg hp.le (Nat.cast_nonneg _)
  have hQ : 0≤Q := Real.sqrt_nonneg _
  have hM : 0≤M := joint_nonneg_all D m m 0 le_rfl z hz.le f hf
  have hQsq : Q^2=jointExpect D m m 0 z (fun l => (f l)^2) :=
    Real.sq_sqrt (joint_nonneg_all D m m 0 le_rfl z hz.le _ (fun _ => sq_nonneg _))
  have hMQ : M≤Q := joint_expect_le_sqrt_sq D m m 0 le_rfl z hz.le f
  have hmom := actual_scaled_lag_moments i m 0 z hz hz1
  rw [←joint_marginal D i m m 0 hi le_rfl z hz.le (fun l => p*(l:ℝ)),
    ←joint_marginal D i m m 0 hi le_rfl z hz.le (fun l => (p*(l:ℝ))^2)] at hmom
  have hM3 : M≤3/2 := hmom.1
  have hQ3 : Q^2≤3 := by rw [hQsq]; exact hmom.2
  have hQ74 : Q≤7/4 := le_of_sq hQ (by norm_num) (by linarith only [hQ3])
  have hQc : Q≤7/8+(45/32)*Real.exp (-t/2)+(1/2)*Real.exp (-t) := by
    have h := actual_norm_budget i m 0 lam hl.le
    rw [←joint_marginal D i m m 0 hi le_rfl z hz.le (fun l => (p*(l:ℝ))^2)] at h
    have he1 : Real.exp (-lam*(2:ℝ)^i/2) = Real.exp (-t/2) := by
      congr 1
      dsimp [t]
      ring
    have he2 : Real.exp (-lam*(2:ℝ)^i) = Real.exp (-t) := by
      congr 1
      dsimp [t]
      ring
    rw [he1,he2] at h
    exact h
  have hQC : Q≤C := le_min hQ74 hQc
  have hMC : M≤min C (3/2) := le_min (hMQ.trans hQC) hM3
  have hcap (l : ℕ → ℕ) (hlag : CapOK D m l) : (l i:ℝ)≤N/t := by
    have hn : l i*2^i≤m :=
      (Nat.mul_le_mul_right _ (hlag i hi)).trans (Nat.div_mul_le_self m (2^i))
    have hR : (l i:ℝ)*(2:ℝ)^i≤(m:ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ ht).2
    dsimp [N,t]
    nlinarith only [mul_le_mul_of_nonneg_left hR hl.le]
  have hpcap (l : ℕ → ℕ) (hlag : CapOK D m l) : f l≤p*N/t := by
    calc
      f l ≤ p*(N/t) := mul_le_mul_of_nonneg_left (hcap l hlag) hp.le
      _ = _ := by ring
  have hC0 : 0≤C := hQ.trans hQC
  have hc0 : 0≤min C (3/2) := hM.trans hMC
  have hcap0 : 0≤p*N/t := by positivity
  have hQcap : Q^2≤(p*N/t)*M := by
    rw [hQsq]
    have h := joint_mono_cap D m m 0 le_rfl z hz.le
      (fun l => (f l)^2) (fun l => (p*N/t)*f l) (by
        intro l hlag
        nlinarith only [mul_le_mul_of_nonneg_right (hpcap l hlag) (hf l)])
    rw [joint_scale D m m 0 le_rfl z hz.le] at h
    exact h
  have hQcapC : Q^2≤p*N/t*C :=
    hQcap.trans (mul_le_mul_of_nonneg_left (hMQ.trans hQC) hcap0)
  have hQcap3 : Q^2≤p*N/t*(3/2) :=
    hQcap.trans (mul_le_mul_of_nonneg_left hM3 hcap0)
  have hMcap : M^2≤p*N/t*M := (pow_le_pow_left₀ hM hMQ 2).trans hQcap
  have hMcapC : M^2≤p*N/t*min C (3/2) :=
    hMcap.trans (mul_le_mul_of_nonneg_left hMC hcap0)
  have hMcap3 : M^2≤p*N/t*(3/2) :=
    hMcap.trans (mul_le_mul_of_nonneg_left hM3 hcap0)
  have hscale : (fun l : ℕ → ℕ => a*(l i:ℝ))=(fun l => (a/p)*f l) := by
    funext l
    dsimp [f]
    field_simp [ne_of_gt hp]
  have hnorm : actualNorm D m z (fun l => a*(l i:ℝ))=a/p*Q := by
    rw [hscale,actualNorm_scale D m z hz.le _ (div_nonneg ha hp.le)]
  have hmean : jointExpect D m m 0 z (fun l => a*(l i:ℝ))=a/p*M := by
    rw [hscale,joint_scale D m m 0 le_rfl z hz.le]
  dsimp only
  change fourBounds (actualNorm D m z (fun l => a*(l i:ℝ))/Real.sqrt N)
    a p t N C (Real.exp (-t)) ∧
    fourBounds (jointExpect D m m 0 z (fun l => a*(l i:ℝ))/Real.sqrt N)
    a p t N (min C (3/2)) (Real.exp (-t))
  rw [hnorm,hmean]
  exact ⟨four_bounds Q a p t N C (Real.exp (-t)) hQ ha hp ht hN hC0 hpy ha'
      hQC hQcapC hQcap3,
    four_bounds M a p t N (min C (3/2)) (Real.exp (-t)) hM ha hp ht hN hc0 hpy ha'
      hMC hMcapC hMcap3⟩

#print axioms four_bounds
#print axioms actual_coarse_layer_bounds

end
end Swarm.BBFM7.NormalizedCoarseDeficit
