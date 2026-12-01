import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Single-layer integrated angular recovery for the literal q=0 source.
The first-moment chord, integrated before discretizing frequency, suffices
for the new full-domain certificate. This bypasses quadratic exponential
series and multilevel angular moment estimates. The remaining interval
certificate soundness and full signed integral comparison are separate.
-/

open Finset Polynomial BinaryResearch MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.IntegratedChordSource

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SignedError ActualSignedArc128
open OuterReferenceMoments OuterUnconditionalCurvature

noncomputable section

private lemma nonneg_from_derivative (f g : ℝ → ℝ)
    (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hc : Continuous f := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        exact hg t (interior_subset ht))
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rwa [h0] at h

private lemma sin_three_lower (x : ℝ) (hx : 0 ≤ x) :
    x-x^3/6 ≤ Real.sin x := by
  have h := (le_abs_self (x-Real.sin x)).trans (Real.abs_sub_sin_le x)
  rw [abs_of_nonneg hx] at h
  linarith only [h]

private lemma cos_four_upper (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1-x^2/2+x^4/24 := by
  have h := nonneg_from_derivative
    ((((fun x => (1:ℝ))-fun x => x^2/2)+fun x => x^4/24)-Real.cos)
    (fun t => 0 - ((2:ℕ):ℝ)*t^(2-1)/2 + ((4:ℕ):ℝ)*t^(4-1)/24 - -Real.sin t)
    (by norm_num)
    (fun t => ((((hasDerivAt_const t (1:ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub
      (Real.hasDerivAt_cos t)))
    (fun t ht => by
      have hs := sin_three_lower t ht
      ring_nf
      linarith only [hs]) x hx
  change 0 ≤ 1-x^2/2+x^4/24-Real.cos x at h
  linarith only [h]

private lemma sin_five_upper (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ x-x^3/6+x^5/120 := by
  have h := nonneg_from_derivative
    ((((fun x => x)-fun x => x^3/6)+fun x => x^5/120)-Real.sin)
    (fun t => 1 - ((3:ℕ):ℝ)*t^(3-1)/6 + ((5:ℕ):ℝ)*t^(5-1)/120 - Real.cos t)
    (by norm_num)
    (fun t => ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub
      (Real.hasDerivAt_sin t)))
    (fun t ht => by
      have hc := cos_four_upper t ht
      ring_nf
      linarith only [hc]) x hx
  change 0 ≤ x-x^3/6+x^5/120-Real.sin x at h
  linarith only [h]

private lemma cos_six_lower (x : ℝ) (hx : 0 ≤ x) :
    1-x^2/2+x^4/24-x^6/720 ≤ Real.cos x := by
  have h := nonneg_from_derivative
    (Real.cos - ((((fun x => (1:ℝ))-fun x => x^2/2)+fun x => x^4/24)-fun x => x^6/720))
    (fun t => -Real.sin t -
      (0 - ((2:ℕ):ℝ)*t^(2-1)/2 + ((4:ℕ):ℝ)*t^(4-1)/24 - ((6:ℕ):ℝ)*t^(6-1)/720))
    (by norm_num)
    (fun t => (Real.hasDerivAt_cos t).sub
      ((((hasDerivAt_const t (1:ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720)))
    (fun t ht => by
      have hs := sin_five_upper t ht
      ring_nf
      linarith only [hs]) x hx
  change 0 ≤ Real.cos x-(1-x^2/2+x^4/24-x^6/720) at h
  linarith only [h]

/-- Exact lower polynomial used by the small-tilt angular certificate. -/
def sincLower (x : ℝ) : ℝ := 1-x^2/6+x^4/120-x^6/5040

theorem sin_seven_lower (x : ℝ) (hx : 0 ≤ x) :
    x*sincLower x ≤ Real.sin x := by
  have h := nonneg_from_derivative
    (Real.sin - ((((fun x => x)-fun x => x^3/6)+fun x => x^5/120)-fun x => x^7/5040))
    (fun t => Real.cos t -
      (1 - ((3:ℕ):ℝ)*t^(3-1)/6 + ((5:ℕ):ℝ)*t^(5-1)/120 - ((7:ℕ):ℝ)*t^(7-1)/5040))
    (by norm_num)
    (fun t => (Real.hasDerivAt_sin t).sub
      ((((hasDerivAt_id t).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub
        ((hasDerivAt_pow 7 t).div_const 5040)))
    (fun t ht => by
      have hc := cos_six_lower t ht
      ring_nf
      linarith only [hc]) x hx
  change 0 ≤ Real.sin x-(x-x^3/6+x^5/120-x^7/5040) at h
  unfold sincLower
  nlinarith only [h]

theorem sinc_nonneg (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    0 ≤ sincLower x := by
  have hprod : 0 ≤ (2-x)*(2+x) :=
    mul_nonneg (sub_nonneg.mpr hx2) (by linarith)
  have hsq : x^2 ≤ 4 := by nlinarith only [hprod]
  have h2 : 0 ≤ 1-x^2/6 := by nlinarith only [hsq]
  have h := mul_nonneg (show 0 ≤ x^4 by positivity)
    (show 0 ≤ 1/120-x^2/5040 by linarith only [hsq])
  unfold sincLower
  nlinarith only [h,h2]

theorem sinc_antitone : AntitoneOn sincLower (Icc 0 2) := by
  have hd (t : ℝ) : HasDerivAt sincLower (-t/3+t^3/30-t^5/840) t := by
    have hd0 : HasDerivAt
        ((((fun x => (1:ℝ))-fun x => x^2/6)+fun x => x^4/120)-fun x => x^6/5040)
        (0 - ((2:ℕ):ℝ)*t^(2-1)/6 + ((4:ℕ):ℝ)*t^(4-1)/120 - ((6:ℕ):ℝ)*t^(6-1)/5040) t :=
      ((((hasDerivAt_const t (1:ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 120)).sub
        ((hasDerivAt_pow 6 t).div_const 5040))
    have hf : ((((fun x => (1:ℝ))-fun x => x^2/6)+fun x => x^4/120)-fun x => x^6/5040) =
        sincLower := by
      funext x
      dsimp
      unfold sincLower
      ring
    have hdr : (0 - ((2:ℕ):ℝ)*t^(2-1)/6 + ((4:ℕ):ℝ)*t^(4-1)/120 -
        ((6:ℕ):ℝ)*t^(6-1)/5040) = -t/3+t^3/30-t^5/840 := by ring
    rw [← hf,← hdr]
    exact hd0
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 2)
    (continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd t).deriv]
  have hmem : t ∈ Icc (0:ℝ) 2 := interior_subset ht
  have hsq : t^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmem.2)
      (show 0 ≤ 2+t by linarith only [hmem.1])]
  have h := mul_nonpos_of_nonneg_of_nonpos hmem.1
    (show -1/3+t^2/30-t^4/840 ≤ 0 by
      nlinarith only [hsq,show 0 ≤ t^4 by positivity])
  nlinarith only [h]

/-- Pointwise outward angular bound for one original or merged bit. -/
theorem angular_sinc_lower (p w theta B vl : ℝ)
    (_hp : 0 ≤ p) (_hp1 : p ≤ 1)
    (hvl : 0 ≤ vl) (hv : vl ≤ variance p)
    (hx : 0 ≤ w*theta/2) (hB : w*theta/2 ≤ B) (hB2 : B ≤ 2) :
    vl*(w*theta)^2/2*(sincLower B)^2 ≤ angular theta (p,w) := by
  have hB0 : 0 ≤ B := hx.trans hB
  have hsin : (w*theta/2)*sincLower B ≤ Real.sin (w*theta/2) := calc
    _ ≤ (w*theta/2)*sincLower (w*theta/2) :=
      mul_le_mul_of_nonneg_left
        (sinc_antitone ⟨hx,hB.trans hB2⟩ ⟨hB0,hB2⟩ hB) hx
    _ ≤ _ := sin_seven_lower _ hx
  have hsq := pow_le_pow_left₀
    (mul_nonneg hx (sinc_nonneg B hB0 hB2)) hsin 2
  have hc : 1-Real.cos (w*theta) = 2*(Real.sin (w*theta/2))^2 := by
    have h := Real.cos_two_mul_eq_one_sub (w*theta/2)
    rw [show 2*(w*theta/2) = w*theta by ring] at h
    linarith only [h]
  have h1 : (w*theta)^2/2*(sincLower B)^2 ≤ 1-Real.cos (w*theta) := by
    rw [hc]
    nlinarith only [hsq]
  change _ ≤ variance p*(1-Real.cos (w*theta))
  calc
    _ = vl*((w*theta)^2/2*(sincLower B)^2) := by ring
    _ ≤ vl*(1-Real.cos (w*theta)) := mul_le_mul_of_nonneg_left h1 hvl
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (Real.cos_le_one _))

/-- Uniform omission reserve, from the exponential tangent at t=2.
No dyadic depth or finite cutoff is used. -/
theorem scaled_logistic_variance_cap (t : ℝ) (ht : 0 ≤ t) :
    t^2*ReferenceVariance.v t ≤ 9/16 := by
  have he := Real.add_one_le_exp (t/2-1)
  have h1 : t/2 ≤ Real.exp (t/2-1) := by linarith only [he]
  have hsq := pow_le_pow_left₀ (show 0 ≤ t/2 by linarith) h1 2
  have he2 : Real.exp (t/2-1)^2 = Real.exp (t-2) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rw [he2] at hsq
  have he3 : Real.exp (t-2)*Real.exp (-t) = Real.exp (-2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-t)).le
  rw [he3] at hp
  have hexp : (64/9:ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (x := (2:ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  have hneg := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-2)).le
  rw [show Real.exp 2*Real.exp (-2)=1 by rw [← Real.exp_add]; norm_num] at hneg
  have hv := mul_le_mul_of_nonneg_left (ReferenceVariance.v_le_decay t) (sq_nonneg t)
  nlinarith only [hp,hneg,hv]

theorem angular_omission_cap (lam w theta : ℝ) (hl : 0 < lam) (hw : 0 ≤ w) :
    angular theta (probability (Real.exp (-(lam*w))),w) ≤
      (9/32)*(theta/lam)^2 := by
  have ht : 0 ≤ lam*w := mul_nonneg hl.le hw
  have hv := ReferenceVariance.v_nonneg (lam*w) ht
  have hc : 1-Real.cos (w*theta) ≤ (w*theta)^2/2 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := w*theta)]
  have hscaled := scaled_logistic_variance_cap (lam*w) ht
  change variance (probability (Real.exp (-(lam*w))))*(1-Real.cos (w*theta)) ≤ _
  rw [variance_probability_exp_neg]
  calc
    _ ≤ ReferenceVariance.v (lam*w)*((w*theta)^2/2) :=
      mul_le_mul_of_nonneg_left hc hv
    _ = ((lam*w)^2*ReferenceVariance.v (lam*w))*((theta/lam)^2/2) := by
      field_simp [hl.ne']
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hscaled
        (show 0 ≤ (theta/lam)^2/2 by positivity)
      nlinarith only [h]

/-- Exact algebra retaining the recoverable original-group payment.
The second positive part, for a merged group, can simply be dropped. -/
theorem group_recovery (M L o g : ℝ) (hL : 0 ≤ L) (_hLM : L ≤ M) :
    M*min o g+(M-L)*max 0 (o-g) ≤ (M-L)*o+L*g := by
  rcases le_total o g with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    nlinarith only [mul_nonneg hL (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring_nf
    exact le_rfl

def groupLower (depth m : ℕ) (o g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range depth, (levelRow i m:ℝ)*min (o i) (g i)

theorem actual_group_recovery (depth m j : ℕ) (hj : j < depth)
    (z theta B : ℝ) (l : ℕ → ℕ) (hcap : CapOK depth m l)
    (o g : ℕ → ℝ)
    (ho : ∀ i < depth, o i ≤
      2*clipped theta B (probability (levelTilt i z),(2:ℝ)^i))
    (hg : ∀ i < depth, g i ≤
      clipped theta B (probability ((levelTilt i z)^2),2*(2:ℝ)^i)) :
    groupLower depth m o g+
      ((levelRow j m:ℝ)-(l j:ℝ))*max 0 (o j-g j) ≤
      bitSum (clipped theta B) (actualBits depth m z l) := by
  rw [actual_bitSum]
  have hmem : j ∈ range depth := mem_range.mpr hj
  let extra := fun i : ℕ =>
    ((levelRow i m:ℝ)-(l i:ℝ))*max 0 (o i-g i)
  have hs : (∑ i ∈ range depth, ((levelRow i m:ℝ)*min (o i) (g i)+
      (if i=j then extra i else 0))) ≤
      ∑ i ∈ range depth, (((2*(levelRow i m-l i):ℕ):ℝ)*
        clipped theta B (probability (levelTilt i z),(2:ℝ)^i)+
        (l i:ℝ)*clipped theta B
          (probability ((levelTilt i z)^2),2*(2:ℝ)^i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hil : l i ≤ levelRow i m := by
      rw [levelRow_div]
      exact hcap i (mem_range.mp hi)
    have hr : (l i:ℝ) ≤ (levelRow i m:ℝ) := by exact_mod_cast hil
    have hd : 0 ≤ (levelRow i m:ℝ)-(l i:ℝ) := sub_nonneg.mpr hr
    have hrec := group_recovery (levelRow i m:ℝ) (l i:ℝ)
      (o i) (g i) (Nat.cast_nonneg _) hr
    have hmin : (if i=j then extra i else 0) ≤ extra i := by
      dsimp [extra]
      split_ifs
      · exact le_rfl
      · positivity
    have h1 := mul_le_mul_of_nonneg_left (ho i (mem_range.mp hi)) hd
    have h2 := mul_le_mul_of_nonneg_left (hg i (mem_range.mp hi)) (Nat.cast_nonneg (l i))
    push_cast [Nat.cast_sub hil]
    dsimp [extra] at hmin
    nlinarith only [hrec,hmin,h1,h2]
  rw [Finset.sum_add_distrib] at hs
  have he : (∑ i ∈ range depth, if i=j then extra i else 0) = extra j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [hne]
    · intro hn
      exact (hn hmem).elim
  rw [he] at hs
  exact hs

/-- Literal retained-factor transport: arbitrary two omissions (or any
count), all levels, no independent lag variables. The only scalar inputs
are lower bounds on the two actual angular bit-group payments. -/
theorem actual_retained_recovery (d m j k : ℕ) (hj : j < d+1)
    (z theta B : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (l : ℕ → ℕ) (hcap : CapOK (d+1) m l)
    (o g : ℕ → ℝ)
    (ho : ∀ i < d+1, o i ≤
      2*clipped theta B (probability (levelTilt i z),(2:ℝ)^i))
    (hg : ∀ i < d+1, g i ≤
      clipped theta B (probability ((levelTilt i z)^2),2*(2:ℝ)^i)) :
    retained k (signedFactors (actualBits (d+1) m z l) theta) ≤
      Real.exp (-groupLower (d+1) m o g+(k:ℝ)*B-
        ((levelRow j m:ℝ)-(l j:ℝ))*max 0 (o j-g j)) := by
  let bs := actualBits (d+1) m z l
  have hlag : ∀ i ≤ d, l i ≤ m/2^i := fun i hi =>
    hcap i (Nat.lt_succ_of_le hi)
  have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    dsimp [bs]
    rw [actualBits_dyadic]
    exact path_probs _ (dyadic_layers_ok m d 0 z l hz hz1 hlag (Nat.zero_le _))
  have hr := retained_weight_payment bs theta 1 B zero_le_one hB
    (clipped theta B) hp
    (fun a _ => ⟨clipped_le theta B a,factor_clipped theta B a⟩) k
  have hs := actual_group_recovery (d+1) m j hj z theta B l hcap o g ho hg
  rw [signedFactors,signed_retained_eq]
  apply hr.trans
  apply Real.exp_le_exp.mpr
  change -1*(bitSum (clipped theta B) bs-(k:ℝ)*B) ≤ _
  dsimp [bs]
  linarith only [hs]

def fraction (i m : ℕ) (l : ℕ → ℕ) : ℝ :=
  (l i:ℝ)/(levelRow i m:ℝ)

theorem fraction_bounds (depth m i : ℕ) (hi : i < depth)
    (hrow : 0 < levelRow i m) (l : ℕ → ℕ) (hl : CapOK depth m l) :
    0 ≤ fraction i m l ∧ fraction i m l ≤ 1 := by
  have hle : l i ≤ levelRow i m := by
    rw [levelRow_div]
    exact hl i hi
  have hpos : 0 < (levelRow i m:ℝ) := by exact_mod_cast hrow
  unfold fraction
  exact ⟨by positivity,(div_le_iff₀ hpos).2 (by simpa using
    (show (l i:ℝ) ≤ (levelRow i m:ℝ) by exact_mod_cast hle))⟩

/-- The source-law first moment follows directly from the verified #292
marginal, without a quadratic angular-moment or comparison-law premise. -/
theorem actual_fraction_mean (depth m i : ℕ) (hi : i < depth)
    (hrow : 0 < levelRow i m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect depth m m 0 z (fraction i m) ≤
      min 1 ((3/2)/(SmallTilt.prob (levelTilt i z)*(levelRow i m:ℝ))) := by
  let p := SmallTilt.prob (levelTilt i z)
  let C := p*(levelRow i m:ℝ)
  have hp : 0 < p := SmallTilt.prob_pos _ (AllTiltDisplacement.tilt_all i z hz hz1).1
  have hr : 0 < (levelRow i m:ℝ) := by exact_mod_cast hrow
  have hC : 0 < C := mul_pos hp hr
  have h1 := joint_mono_cap depth m m 0 le_rfl z hz.le (fraction i m)
    (fun _ => 1) (fun l hl => (fraction_bounds depth m i hi hrow l hl).2)
  rw [joint_const depth m m 0 le_rfl z hz.le] at h1
  have h2 : jointExpect depth m m 0 z (fun l => p*(l i:ℝ)) ≤ 3/2 := by
    rw [joint_marginal depth i m m 0 hi le_rfl z hz.le
      (fun li => p*(li:ℝ))]
    exact (AllTiltDisplacement.actual_scaled_lag_moments i m 0 z hz hz1).1
  have he : (fun l : ℕ → ℕ => p*(l i:ℝ)) =
      (fun l => C*fraction i m l) := by
    funext l
    dsimp [C,fraction]
    field_simp [hr.ne']
  rw [he,joint_scale depth m m 0 le_rfl z hz.le] at h2
  exact le_min h1 ((le_div_iff₀ hC).2 (by linarith only [h2]))

/-- Normalize the literal retained estimate. The two scalar inequalities
are exactly the checker floor and variance box comparisons. -/
theorem normalized_retained_recovery (d m j k : ℕ) (hj : j < d+1)
    (hrow : 0 < levelRow j m) (z theta B s D C : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (l : ℕ → ℕ) (hcap : CapOK (d+1) m l) (o g : ℕ → ℝ)
    (ho : ∀ i < d+1, o i ≤
      2*clipped theta B (probability (levelTilt i z),(2:ℝ)^i))
    (hg : ∀ i < d+1, g i ≤
      clipped theta B (probability ((levelTilt i z)^2),2*(2:ℝ)^i))
    (hbase : D*s^2+(k:ℝ)*B ≤ groupLower (d+1) m o g)
    (hgap : C*s^2 ≤ (levelRow j m:ℝ)*max 0 (o j-g j)) :
    retained k (signedFactors (actualBits (d+1) m z l) theta) ≤
      Real.exp (-D*s^2)*Real.exp (-(C*s^2*(1-fraction j m l))) := by
  have hr : 0 < (levelRow j m:ℝ) := by exact_mod_cast hrow
  have hf := fraction_bounds (d+1) m j hj hrow l hcap
  have he : ((levelRow j m:ℝ)-(l j:ℝ))*max 0 (o j-g j) =
      ((levelRow j m:ℝ)*max 0 (o j-g j))*(1-fraction j m l) := by
    unfold fraction
    field_simp [hr.ne']
  have hh := mul_le_mul_of_nonneg_right hgap (sub_nonneg.mpr hf.2)
  have h := actual_retained_recovery d m j k hj z theta B hz hz1 hB l hcap o g ho hg
  apply h.trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [he]
  linarith only [hbase,hh]

def reward (i m : ℕ) (C s : ℝ) (l : ℕ → ℕ) : ℝ :=
  Real.exp (-(C*s^2*(1-fraction i m l)))

/-- Integrated linear chord is sufficient. The old endpoint reward
is not substituted before integration. -/
theorem joint_reward_chord (depth m i : ℕ) (hi : i < depth)
    (hrow : 0 < levelRow i m) (z C s a : ℝ)
    (hz : 0 ≤ z) (hC : 0 ≤ C)
    (ha : jointExpect depth m m 0 z (fraction i m) ≤ a) :
    jointExpect depth m m 0 z (reward i m C s) ≤
      a+(1-a)*Real.exp (-(C*s^2)) := by
  let e := Real.exp (-(C*s^2))
  have he : e ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hC (sq_nonneg s)))
  have h := joint_mono_cap depth m m 0 le_rfl z hz (reward i m C s)
    (fun l => (1-e)*fraction i m l+0*(fraction i m l)+e)
    (fun l hl => by
      have hf := fraction_bounds depth m i hi hrow l hl
      have hsec := JointGaussianRecoveredDamping.exp_secant
        (-(C*s^2)) 0 (fraction i m l) hf.1 hf.2
      rw [Real.exp_zero] at hsec
      unfold reward
      rw [show -(C*s^2*(1-fraction i m l)) =
        (1-fraction i m l)*(-(C*s^2))+fraction i m l*0 by ring]
      dsimp [e]
      nlinarith only [hsec])
  rw [joint_linear depth m m 0 le_rfl z hz] at h
  have hh := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr he)
  dsimp [e] at h hh
  nlinarith only [h,hh]

private lemma joint_continuous :
    ∀ (d m a b : ℕ) (z : ℝ) (f : ℝ → (ℕ → ℕ) → ℝ),
      (∀ l, Continuous (fun t => f t l)) →
      Continuous (fun t => jointExpect d m a b z (f t)) := by
  intro d
  induction d with
  | zero => intro m a b z f hf; simp only [jointExpect]; exact hf _
  | succ d ih =>
    intro m a b z f hf
    simp only [jointExpect,conditional,weighted]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ih _ _ _ _ (fun t tail => f t (consLag (m-a+j) tail)) (fun tail => hf _)))).div_const _

def weight (D : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  |s|^r*Real.exp (-D*s^2)

def moment (D : ℝ) (r : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ s, weight D r s ∂μ

theorem reward_expect_bounds (depth m i : ℕ) (hi : i < depth)
    (hrow : 0 < levelRow i m) (z C s : ℝ) (hz : 0 ≤ z) (hC : 0 ≤ C) :
    0 ≤ jointExpect depth m m 0 z (reward i m C s) ∧
      jointExpect depth m m 0 z (reward i m C s) ≤ 1 := by
  have hlo := joint_mono depth m m 0 le_rfl z hz (fun _ => 0)
    (reward i m C s) (fun l => Real.exp_nonneg _)
  rw [joint_const depth m m 0 le_rfl z hz] at hlo
  have hhi := joint_mono_cap depth m m 0 le_rfl z hz (reward i m C s)
    (fun _ => 1) (fun l hl => Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hC (sq_nonneg s))
        (sub_nonneg.mpr (fraction_bounds depth m i hi hrow l hl).2))))
  rw [joint_const depth m m 0 le_rfl z hz] at hhi
  exact ⟨hlo,hhi⟩

/-- The integrability of the actual reward is derived from domination
by the Gaussian weight, not supplied as a probabilistic hypothesis. -/
theorem integrated_actual_chord (depth m i : ℕ) (hi : i < depth)
    (hrow : 0 < levelRow i m) (z C D a : ℝ) (r : ℕ) (μ : Measure ℝ)
    (hz : 0 ≤ z) (hC : 0 ≤ C)
    (ha : jointExpect depth m m 0 z (fraction i m) ≤ a)
    (h0 : Integrable (weight D r) μ) (h1 : Integrable (weight (D+C) r) μ) :
    (∫ s, weight D r s*jointExpect depth m m 0 z (reward i m C s) ∂μ) ≤
      a*moment D r μ+(1-a)*moment (D+C) r μ := by
  let F := fun s => weight D r s*jointExpect depth m m 0 z (reward i m C s)
  let G := fun s => a*weight D r s+(1-a)*weight (D+C) r s
  have hW : Continuous (weight D r) := by unfold weight; fun_prop
  have hE : Continuous (fun s => jointExpect depth m m 0 z (reward i m C s)) :=
    joint_continuous depth m m 0 z (fun s l => reward i m C s l)
      (fun l => by unfold reward; fun_prop)
  have hF : Integrable F μ := by
    apply h0.mono_nonneg (hW.mul hE).aestronglyMeasurable
    · apply ae_of_all
      intro s
      exact mul_nonneg (by unfold weight; positivity)
        (reward_expect_bounds depth m i hi hrow z C s hz hC).1
    · apply ae_of_all
      intro s
      dsimp [F]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left
          (reward_expect_bounds depth m i hi hrow z C s hz hC).2
          (show 0 ≤ weight D r s by unfold weight; positivity)
  have hG : Integrable G μ := (h0.const_mul a).add (h1.const_mul (1-a))
  have hp : F ≤ G := by
    intro s
    have hh := joint_reward_chord depth m i hi hrow z C s a hz hC ha
    calc
      F s ≤ weight D r s*(a+(1-a)*Real.exp (-(C*s^2))) :=
        mul_le_mul_of_nonneg_left hh (by unfold weight; positivity)
      _ = G s := by
        dsimp [G,weight]
        rw [show -(D+C)*s^2 = -D*s^2+ -(C*s^2) by ring, Real.exp_add]
        ring
  calc
    _ ≤ ∫ s, G s ∂μ := integral_mono hF hG hp
    _ = _ := by
      dsimp [G,moment]
      rw [integral_add (h0.const_mul a) (h1.const_mul (1-a))]
      simp only [integral_const_mul]

/-- The adverse signed cubic cross payment needs only a pointwise
nonnegative square, not Cauchy--Schwarz for a product measure. -/
theorem joint_young (depth m : ℕ) (z T : ℝ) (hz : 0 ≤ z) (hT : 0 < T)
    (X W : (ℕ → ℕ) → ℝ) :
    jointExpect depth m m 0 z (fun l => X l*W l) ≤
      (1/(2*T))*jointExpect depth m m 0 z (fun l => (X l)^2)+
      (T/2)*jointExpect depth m m 0 z (fun l => (W l)^2) := by
  have h := joint_mono depth m m 0 le_rfl z hz (fun l => X l*W l)
    (fun l => (1/(2*T))*(X l)^2+(T/2)*(W l)^2+0)
    (fun l => by
      apply (mul_le_mul_iff_right₀ (show 0 < 2*T by positivity)).mp
      have he : (2*T)*((1/(2*T))*(X l)^2+(T/2)*(W l)^2+0) =
          (X l)^2+T^2*(W l)^2 := by
        field_simp [hT.ne']
        ring
      rw [he]
      nlinarith only [sq_nonneg (X l-T*W l)])
  rw [joint_linear depth m m 0 le_rfl z hz,add_zero] at h
  exact h

/-- Same numerical square-root witness as the original checker. The
explicit positive Young parameter is rational whenever A,J,R are.
No new integration or square-root evaluation is necessary. -/
theorem scalar_young_witness (A J K R : ℝ) (hA : 0 < A) (hJ : 0 < J)
    (hR : 0 < R) (h : J*K ≤ R^2) :
    ∃ T : ℝ, 0 < T ∧ (1/(2*T))*(A^2*J)+(T/2)*K ≤ A*R := by
  let T := A*J/R
  have hT : 0 < T := by dsimp [T]; positivity
  have h1 : A^2*J/T = A*R := by
    dsimp [T]
    field_simp [hA.ne',hJ.ne',hR.ne']
  have h2 : T*K ≤ A*R := by
    dsimp [T]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hR).2
    have hh := mul_le_mul_of_nonneg_left h hA.le
    nlinarith only [hh]
  refine ⟨T,hT,?_⟩
  have he : (1/(2*T))*(A^2*J)+(T/2)*K = (A^2*J/T+T*K)/2 := by
    field_simp [hT.ne']
  rw [he,h1]
  linarith only [h2]

/-- Integrate Young's payment with any nonnegative deterministic
weight. The reward-square integral can use a separately selected
original-group lower bound; no product of marginal bounds is used. -/
theorem integrated_young (depth m : ℕ) (z T A J K : ℝ) (μ : Measure ℝ)
    (H : ℝ → ℝ) (X : (ℕ → ℕ) → ℝ) (W : ℝ → (ℕ → ℕ) → ℝ)
    (hz : 0 ≤ z) (hT : 0 < T) (hH : ∀ s, 0 ≤ H s)
    (hX : jointExpect depth m m 0 z (fun l => (X l)^2) ≤ A^2)
    (h0 : Integrable H μ)
    (h1 : Integrable (fun s => H s*jointExpect depth m m 0 z (fun l => (W s l)^2)) μ)
    (h2 : Integrable (fun s => H s*jointExpect depth m m 0 z (fun l => X l*W s l)) μ)
    (hJ : (∫ s,H s ∂μ) ≤ J)
    (hK : (∫ s,H s*jointExpect depth m m 0 z (fun l => (W s l)^2) ∂μ) ≤ K) :
    (∫ s,H s*jointExpect depth m m 0 z (fun l => X l*W s l) ∂μ) ≤
      (1/(2*T))*(A^2*J)+(T/2)*K := by
  let a := (1/(2*T))*A^2
  let b := T/2
  let F := fun s => H s*jointExpect depth m m 0 z (fun l => X l*W s l)
  let G := fun s => a*H s+b*(H s*jointExpect depth m m 0 z (fun l => (W s l)^2))
  have hG : Integrable G μ := (h0.const_mul a).add (h1.const_mul b)
  have hp : F ≤ G := by
    intro s
    have hy := joint_young depth m z T hz hT X (W s)
    have hx := mul_le_mul_of_nonneg_left hX (show 0 ≤ 1/(2*T) by positivity)
    have hh := mul_le_mul_of_nonneg_left (show
      jointExpect depth m m 0 z (fun l => X l*W s l) ≤
        a+b*jointExpect depth m m 0 z (fun l => (W s l)^2) by
          dsimp [a,b]; linarith only [hy,hx]) (hH s)
    dsimp [F,G]
    nlinarith only [hh]
  calc
    _ ≤ ∫ s,G s ∂μ := integral_mono h2 hG hp
    _ = a*(∫ s,H s ∂μ)+b*(∫ s,H s*jointExpect depth m m 0 z
        (fun l => (W s l)^2) ∂μ) := by
      dsimp [G]
      rw [integral_add (h0.const_mul a) (h1.const_mul b)]
      simp only [integral_const_mul]
    _ ≤ _ := by
      have hJ' := mul_le_mul_of_nonneg_left hJ (show 0 ≤ a by dsimp [a]; positivity)
      have hK' := mul_le_mul_of_nonneg_left hK (show 0 ≤ b by dsimp [b]; positivity)
      dsimp [a,b] at hJ' hK' ⊢
      nlinarith only [hJ',hK']


private lemma continuous_signed_damp (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).damp) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_signed_imagCost (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_signed_realCost (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).realCost) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_retained (bs : List (ℝ × ℝ)) (k : ℕ) :
    Continuous (fun t => retained k (signedFactors bs t)) := by
  induction bs generalizing k with
  | nil =>
    simp only [signedFactors,List.map_nil,retained]
    exact continuous_const
  | cons a bs ih =>
    cases k with
    | zero =>
      change Continuous (fun t =>
        (signedBernoulli a.1 (a.2*t)).damp*retained 0 (signedFactors bs t))
      exact (continuous_signed_damp a).mul (ih 0)
    | succ k =>
      change Continuous (fun t => max (retained k (signedFactors bs t))
        ((signedBernoulli a.1 (a.2*t)).damp*retained (k+1) (signedFactors bs t)))
      exact (ih k).max ((continuous_signed_damp a).mul (ih (k+1)))

private lemma continuous_sumI (bs : List (ℝ × ℝ)) :
    Continuous (fun t => sumI (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,sumI,List.sum_nil]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t =>
      (signedBernoulli a.1 (a.2*t)).imagCost+sumI (signedFactors bs t))
    exact (continuous_signed_imagCost a).add ih

private lemma continuous_sumE (bs : List (ℝ × ℝ)) :
    Continuous (fun t => sumE (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,sumE,List.sum_nil]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t =>
      (signedBernoulli a.1 (a.2*t)).realCost+sumE (signedFactors bs t))
    exact (continuous_signed_realCost a).add ih

private lemma continuous_pairI (bs : List (ℝ × ℝ)) :
    Continuous (fun t => pairI (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,pairI]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost*
      sumI (signedFactors bs t)+pairI (signedFactors bs t))
    exact ((continuous_signed_imagCost a).mul (continuous_sumI bs)).add ih

theorem signed_error_continuous (d m : ℕ) (lam S : ℝ) (l : ℕ → ℕ) :
    Continuous (fun theta => signedPathErrorS d m lam S theta l) := by
  let bs := actualBits d m (Real.exp (-lam)) l
  have hβ : Continuous (fun t : ℝ => t/lam) := by fun_prop
  exact (((continuous_retained bs 1).mul (continuous_sumE bs)).add
    ((continuous_retained bs 2).mul (continuous_pairI bs))).add
    ((hβ.mul continuous_const).mul
      ((continuous_retained bs 1).mul (continuous_sumI bs)))

theorem actual_signed_error_integrable (d m : ℕ) (lam S a b : ℝ) :
    IntervalIntegrable (fun theta => 2*(1-Real.cos theta)*
      jointExpect d m m 0 (Real.exp (-lam)) (signedPathErrorS d m lam S theta))
      volume a b := by
  have hc := joint_continuous d m m 0 (Real.exp (-lam))
    (fun t l => signedPathErrorS d m lam S t l)
    (fun l => signed_error_continuous d m lam S l)
  have hw : Continuous (fun t : ℝ => 2*(1-Real.cos t)) := by fun_prop
  exact (hw.mul hc).intervalIntegrable a b

/-- The actual finite-window bridge now has no separate integrability
premise. Its remaining margin premise is the real scalar-certificate
obligation, not a new assumption of coefficient log-concavity. -/
theorem actual_finite_window_lc_of_margin (m k : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hk1 : 1 ≤ k)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-lam))-4/lam)
    (hmarg :
      (∫ theta in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos theta)*
          jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
            (signedPathErrorS (Nat.log 2 m+1) m lam 4 theta))+
      (∫ theta in (9*lam/32)..Real.pi,
        2*(1-Real.cos theta)*
          |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta|) ≤
      ∫ theta in (0:ℝ)..(9*lam/32),
        2*(1-Real.cos theta)*
          mixGaussian (Nat.log 2 m+1) m (Real.exp (-lam)) theta k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k^2 := by
  exact finite_window_outer_lc_of_curvature_margin m k lam 4 hl hl8
    (by norm_num) hk1 hk hmarg
    (actual_signed_error_integrable (Nat.log 2 m+1) m lam 4 0 (9*lam/32))


end
end Swarm.BBFM7.IntegratedChordSource
