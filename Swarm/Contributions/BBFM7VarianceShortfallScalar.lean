import Swarm.Contributions.BBFM7VarianceShortfallReference

/-! Deterministic scalar transport for the global negative-variance
shortfall. The omitted fine part vanishes identically; the entire
arbitrary-depth coarse tail has a single analytic 10^-8 payment. -/
open Finset MeasureTheory Set
open scoped BigOperators Interval
namespace Swarm.BBFM7.VarianceShortfallReference
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ReferenceVariance OuterReferenceMoments OuterDependentMoments OuterFourierDamping
open ActualGaussianIntegral AllTiltDisplacement
noncomputable section
set_option maxHeartbeats 2000000

def normalizedLoss (t N0 : ℝ) : ℝ :=
  t^2*max 0 (2*v t-4*v (2*t))*min (1/t) ((3/2)/(p t*N0))

theorem normalized_negative_budget (d m : ℕ) (lam N0 : ℝ)
    (hl : 0 < lam) (hN0 : 0 < N0) (hN : N0 ≤ (m:ℝ)*lam) :
    (lam^2/((m:ℝ)*lam))*negativeBudget d m (Real.exp (-lam)) ≤
      ∑ i ∈ range d, normalizedLoss (lam*(2:ℝ)^i) N0 := by
  let N := (m:ℝ)*lam
  let z := Real.exp (-lam)
  have hNp : 0 < N := hN0.trans_le hN
  change (lam^2/N)*negativeBudget d m z ≤ _
  unfold negativeBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let t := lam*(2:ℝ)^i
  have ht : 0 < t := by dsimp [t]; positivity
  have hp : 0 < p t := by unfold p; positivity
  have ht_eq : levelTilt i z = Real.exp (-t) := by
    dsimp [z,t]
    rw [levelTilt_exp_neg,D_eq]
  have ht_eq2 : (levelTilt i z)^2 = Real.exp (-(2*t)) := by
    rw [ht_eq,pow_two,← Real.exp_add]
    congr 1
    ring
  have hp_eq : SmallTilt.prob (levelTilt i z) = p t := by
    change probability (levelTilt i z) = p t
    rw [ht_eq,probability_exp_neg]
  let x := min (levelRow i m:ℝ) ((3/2)/p t)
  have hM : (levelRow i m:ℝ)*t ≤ N := by
    have hc : (levelRow i m:ℝ)*(2:ℝ)^i ≤ (m:ℝ) := by
      exact_mod_cast level_capacity i m
    have hh := mul_le_mul_of_nonneg_left hc hl.le
    dsimp [N,t]
    linarith only [hh]
  have hxM : x ≤ (levelRow i m:ℝ) := min_le_left _ _
  have hxp : x ≤ (3/2)/p t := min_le_right _ _
  have hc1 : x/N ≤ 1/t := by
    apply (div_le_div_iff₀ hNp ht).2
    have hh := (mul_le_mul_of_nonneg_right hxM ht.le).trans hM
    simpa only [one_mul] using hh
  have hc2 : x/N ≤ (3/2)/(p t*N0) := by
    apply (div_le_div_iff₀ hNp (mul_pos hp hN0)).2
    have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).1 hxp) hN0.le
    have hNN := mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 3/2)
    change _ ≤ (3/2:ℝ)*N at hNN
    linarith only [hh,hNN]
  unfold lossCoeff
  rw [ht_eq,ht_eq2,variance_probability_exp_neg,variance_probability_exp_neg,hp_eq]
  change (lam^2/N)*(((2:ℝ)^i)^2*max 0 (2*v t-4*v (2*t))*x) ≤
    normalizedLoss t N0
  calc
    _ = t^2*max 0 (2*v t-4*v (2*t))*(x/N) := by dsimp [t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hc1 hc2)
      (mul_nonneg (sq_nonneg t) (le_max_left _ _))

/-- No negative variance displacement at omitted fine scales. -/
theorem normalizedLoss_fine_zero (t N0 : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1/16) :
    normalizedLoss t N0 = 0 := by
  let x := Real.exp (-t)
  have hx : 1/2 ≤ x := by
    have h := Real.add_one_le_exp (-t)
    dsimp [x]
    linarith only [h,ht1]
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h0 : 0 ≤ x := by linarith only [hx]
  have hv (y : ℝ) (hy : 0 ≤ y) :
      variance (probability y) = y/(1+y)^2 := by
    unfold variance probability
    field_simp [show 1+y ≠ 0 by positivity]
    ring
  have hg : 2*variance (probability x) ≤ 4*variance (probability (x^2)) := by
    rw [hv x h0,hv (x^2) (sq_nonneg x)]
    rw [show 2*(x/(1+x)^2)=(2*x)/(1+x)^2 by ring,
      show 4*(x^2/(1+x^2)^2)=(4*x^2)/(1+x^2)^2 by ring]
    apply (div_le_div_iff₀ (by positivity : 0 < (1+x)^2)
      (by positivity : 0 < (1+x^2)^2)).2
    have h4 : x^4 ≤ x^3 := by
      nlinarith only [mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr hx1)]
    have hh : (1+x^2)^2 ≤ 2*x*(1+x)^2 := by
      nlinarith only [hx,h4,sq_nonneg x,pow_nonneg h0 3]
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*x by positivity)]
  have hsq : x^2 = Real.exp (-(2*t)) := by
    dsimp [x]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [hsq] at hg
  dsimp [x] at hg
  rw [variance_probability_exp_neg,variance_probability_exp_neg] at hg
  unfold normalizedLoss
  rw [max_eq_left (sub_nonpos.mpr hg),mul_zero,zero_mul]

lemma normalizedLoss_decay (t N0 : ℝ) (ht : 0 < t) (hN : 0 < N0) :
    normalizedLoss t N0 ≤ 2*t*Real.exp (-t) := by
  have hp : 0 < p t := by unfold p; positivity
  have hcap : 0 ≤ min (1/t) ((3/2)/(p t*N0)) := by positivity
  have hgap : max 0 (2*v t-4*v (2*t)) ≤ 2*Real.exp (-t) := by
    apply max_le
    · positivity
    · linarith only [v_le_decay t,v_nonneg (2*t) (by positivity)]
  have hh := mul_le_mul hgap (min_le_left (1/t) ((3/2)/(p t*N0))) hcap
    (show 0 ≤ 2*Real.exp (-t) by positivity)
  unfold normalizedLoss
  calc
    _ ≤ t^2*(2*Real.exp (-t)*(1/t)) := by
      have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
      linarith only [hh']
    _ = _ := by field_simp [ht.ne']

/-- Every omitted high stride, including arbitrarily large m and depth,
is paid by one 10^-8 scalar. -/
theorem normalizedLoss_coarse_tail (h : ℕ) (a N0 : ℝ)
    (ha : 64 ≤ a) (hN : 0 < N0) :
    (∑ i ∈ range h, normalizedLoss (a*(2:ℝ)^i) N0) ≤ 1/10^8 := by
  have ha0 : 0 < a := by linarith
  have hE2 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have hE64 : (3:ℝ)^32 ≤ Real.exp 64 := by
    calc
      _ ≤ (Real.exp 2)^32 := pow_le_pow_left₀ (by norm_num) hE2 32
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have he64 : (256:ℝ)*Real.exp (-64) ≤ 1/10^8 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have hnum : (256*10^8:ℝ) ≤ (3:ℝ)^32 := by norm_num
    linarith only [hnum,hE64]
  have hcut : Real.exp (-a) ≤ 1/4 := by
    have hh := Real.exp_le_exp.mpr (show -a ≤ -(64:ℝ) by linarith)
    linarith only [hh,he64]
  have hae : a*Real.exp (-a) ≤ 64*Real.exp (-64) := by
    have h := Real.add_one_le_exp (a-64)
    have h' : a/64 ≤ Real.exp (a-64) := by linarith only [h,ha]
    have hh := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-a)).le
    rw [← Real.exp_add,show a-64 + -a = -(64:ℝ) by ring] at hh
    linarith only [hh]
  calc
    _ ≤ ∑ i ∈ range h,2*(a*(2:ℝ)^i)*Real.exp (-(a*(2:ℝ)^i)) :=
      Finset.sum_le_sum (fun i _ => normalizedLoss_decay _ _ (by positivity) hN)
    _ = (2*a)*(∑ i ∈ range h,(2:ℝ)^i*Real.exp (-a*(2:ℝ)^i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [neg_mul]
      ring
    _ ≤ (2*a)*(2*Real.exp (-a)) := mul_le_mul_of_nonneg_left
      (exp_high_weighted_sum h a hcut) (by positivity)
    _ ≤ _ := by linarith only [hae,he64]

/-- The exact scalar table row (before outward rounding). A zero lower
probability is handled by the literal capacity alone. -/
theorem normalizedLoss_row (t N0 tl tu pl vh v2l : ℝ)
    (hN : 0 < N0) (htl : 0 < tl) (ht : tl ≤ t) (htu : t ≤ tu)
    (hpl : pl ≤ p t) (hv : v t ≤ vh) (hv2 : v2l ≤ v (2*t)) :
    normalizedLoss t N0 ≤
      tu^2*max 0 (2*vh-4*v2l)*
        (if 0 < pl then min (1/tl) ((3/2)/(pl*N0)) else 1/tl) := by
  have ht0 := htl.trans_le ht
  have hp : 0 < p t := by unfold p; positivity
  have hcap : 0 ≤ min (1/t) ((3/2)/(p t*N0)) := by positivity
  have h1 : 1/t ≤ 1/tl := by
    apply (div_le_div_iff₀ ht0 htl).2
    simpa only [one_mul] using ht
  have hcap' : min (1/t) ((3/2)/(p t*N0)) ≤
      if 0 < pl then min (1/tl) ((3/2)/(pl*N0)) else 1/tl := by
    split_ifs with hh
    · apply le_min ((min_le_left _ _).trans h1)
      apply (min_le_right _ _).trans
      apply (div_le_div_iff₀ (mul_pos hp hN) (mul_pos hh hN)).2
      have h := mul_le_mul_of_nonneg_right hpl hN.le
      linarith only [h]
    · exact (min_le_left _ _).trans h1
  have hg : max 0 (2*v t-4*v (2*t)) ≤ max 0 (2*vh-4*v2l) :=
    max_le_max le_rfl (by linarith only [hv,hv2])
  unfold normalizedLoss
  have hs := pow_le_pow_left₀ ht0.le htu 2
  exact mul_le_mul (mul_le_mul hs hg (le_max_left _ _) (sq_nonneg tu))
    hcap' hcap (mul_nonneg (sq_nonneg tu) (le_max_left _ _))

/-- Monotone transport of the exact Gaussian reference payment to two
outward Gaussian moments. No selected-level damping is needed. -/
theorem referencePayment_outward (f g s0 a V C : ℝ)
    (hf : 0 ≤ f) (hfg : f ≤ g) (hg1 : g ≤ 1)
    (ha : 0 ≤ a) (ha0 : a ≤ s0) (hV : 0 < V)
    (hC : 1/(12*V) ≤ C) :
    referencePayment f s0 V ≤
      (∫ s in Ioi a,s^2*chordWeight g s)+
      C*(∫ s in Ioi (0:ℝ),s^4*chordWeight g s) := by
  have hg0 : 0 ≤ g := hf.trans hfg
  have hs0 := ha.trans ha0
  have htail : (∫ s in Ioi s0,s^2*chordWeight f s) ≤
      ∫ s in Ioi a,s^2*chordWeight g s := by
    calc
      _ ≤ ∫ s in Ioi s0,s^2*chordWeight g s := by
        apply setIntegral_mono_on ((chord_moment_integrable f 2).mono_set
          (Ioi_subset_Ioi hs0)) ((chord_moment_integrable g 2).mono_set
          (Ioi_subset_Ioi hs0)) measurableSet_Ioi
        intro s _
        exact mul_le_mul_of_nonneg_left (chordWeight_mono s f g hfg) (sq_nonneg s)
      _ ≤ _ := by
        apply setIntegral_mono_set ((chord_moment_integrable g 2).mono_set
          (Ioi_subset_Ioi ha))
        · exact ae_of_all _ (fun s => mul_nonneg (sq_nonneg s)
            (chordWeight_nonneg g s hg0 hg1))
        · exact Filter.Eventually.of_forall (fun s hs => lt_of_le_of_lt ha0 hs)
  have h4 : (∫ s in Ioi (0:ℝ),s^4*chordWeight f s) ≤
      ∫ s in Ioi (0:ℝ),s^4*chordWeight g s := by
    apply setIntegral_mono_on (chord_moment_integrable f 4)
      (chord_moment_integrable g 4) measurableSet_Ioi
    intro s _
    exact mul_le_mul_of_nonneg_left (chordWeight_mono s f g hfg)
      (by positivity : 0 ≤ s^4)
  have h40 : 0 ≤ ∫ s in Ioi (0:ℝ),s^4*chordWeight f s := by
    exact integral_nonneg (fun s => mul_nonneg (by positivity)
      (chordWeight_nonneg f s hf (hfg.trans hg1)))
  have hmul := mul_le_mul hC h4 h40
    ((show 0 ≤ 1/(12*V) by positivity).trans hC)
  unfold referencePayment
  linarith only [htail,hmul]

/-- The exact normalized negative budget and reference-variance bounds
yield the same f and lattice coefficient as the rational checker. -/
theorem shortfall_outward (d m : ℕ) (z V lam N vl neg : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hV : 0 < V)
    (hN : 0 < N) (hvl : 0 < vl)
    (hvar : N*vl ≤ lam^2*V)
    (hneg : lam^2*negativeBudget d m z ≤ N*neg)
    (hneg0 : 0 ≤ neg) :
    shortfallUpper d m z V ≤ min 1 (neg/((9/25)*vl)) ∧
      1/(12*V) ≤ 1/(768*N*vl) := by
  have hden : 0 < (9/25:ℝ)*V := by positivity
  have hden' : 0 < (9/25:ℝ)*vl := by positivity
  have h1 := mul_le_mul_of_nonneg_right hneg hvl.le
  have h2 := mul_le_mul_of_nonneg_right hvar hneg0
  have hcross : negativeBudget d m z*vl ≤ neg*V := by
    apply le_of_mul_le_mul_left _ (show 0 < lam^2 by positivity)
    nlinarith only [h1,h2]
  have hfrac : negativeBudget d m z/((9/25)*V) ≤ neg/((9/25)*vl) := by
    apply (div_le_div_iff₀ hden hden').2
    linarith only [hcross]
  have hl2 := pow_le_pow_left₀ hl.le hl8 2
  have h48 := mul_le_mul_of_nonneg_right hl2 hV.le
  constructor
  · unfold shortfallUpper
    exact min_le_min le_rfl hfrac
  · apply (div_le_div_iff₀ (by positivity : 0 < 12*V)
      (by positivity : 0 < 768*N*vl)).2
    simp only [one_mul]
    linarith only [hvar,h48]

#print axioms normalized_negative_budget
#print axioms normalizedLoss_coarse_tail
#print axioms referencePayment_outward
#print axioms shortfall_outward
end
end Swarm.BBFM7.VarianceShortfallReference
