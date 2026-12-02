import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! The literal angular lower reserve used by the small-tilt fixed-s
certificate. Unlike the group-minimum-only reserve, this retains every
original-group payment simultaneously. The seventh-order sinc bound and
all-stride omission payment are proved analytically; no independence
or free damping assumption is used. The remaining inputs of the final
transport are scalar inequalities for the outward coefficient table. -/

open Finset Set Polynomial BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.LiteralAngularSinc

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open RetainedFourier.SignedError RetainedFourier.LogisticSigns ActualSignedArc128
open OuterReferenceMoments OuterDependentMoments ReferenceVariance

noncomputable section
set_option maxHeartbeats 2000000

private lemma nonneg_of_deriv_chain (f g : ℝ → ℝ)
    (hf : 0 ≤ f 0) (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hg t (interior_subset ht))
  intro t ht
  exact hf.trans (hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht)

def sinc7 (x : ℝ) : ℝ := 1-x^2/6+x^4/120-x^6/5040

/-- A global one-sided Taylor inequality; no alternating-series
assumption about a small argument is needed. -/
theorem sin_ge_sinc7 (x : ℝ) (hx : 0 ≤ x) :
    x*sinc7 x ≤ Real.sin x := by
  let f7 : ℝ → ℝ := fun t => 1-Real.cos t
  let f6 : ℝ → ℝ := fun t => t-Real.sin t
  let f5 : ℝ → ℝ := fun t => Real.cos t-1+t^2/2
  let f4 : ℝ → ℝ := fun t => Real.sin t-t+t^3/6
  let f3 : ℝ → ℝ := fun t => 1-t^2/2+t^4/24-Real.cos t
  let f2 : ℝ → ℝ := fun t => t-t^3/6+t^5/120-Real.sin t
  let f1 : ℝ → ℝ := fun t => Real.cos t-1+t^2/2-t^4/24+t^6/720
  let f0 : ℝ → ℝ := fun t => Real.sin t-t+t^3/6-t^5/120+t^7/5040
  have hpow (n : ℕ) (c t : ℝ) :
      HasDerivAt (fun y : ℝ => y^n/c) ((n:ℝ)*t^(n-1)/c) t :=
    (hasDerivAt_pow n t).div_const c
  have hd6 : ∀ t, HasDerivAt f6 (f7 t) t := fun t => by
    exact ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).congr_deriv (by simp [f7])
  have hd5 : ∀ t, HasDerivAt f5 (f6 t) t := fun t => by
    exact (((Real.hasDerivAt_cos t).sub (hasDerivAt_const t (1:ℝ))).add
      (hpow 2 2 t)).congr_deriv (by dsimp [f6]; ring)
  have hd4 : ∀ t, HasDerivAt f4 (f5 t) t := fun t => by
    exact (((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
      (hpow 3 6 t)).congr_deriv (by dsimp [f5]; ring)
  have hd3 : ∀ t, HasDerivAt f3 (f4 t) t := fun t => by
    exact ((((hasDerivAt_const t (1:ℝ)).sub (hpow 2 2 t)).add
      (hpow 4 24 t)).sub (Real.hasDerivAt_cos t)).congr_deriv
        (by dsimp [f4]; ring)
  have hd2 : ∀ t, HasDerivAt f2 (f3 t) t := fun t => by
    exact ((((hasDerivAt_id t).sub (hpow 3 6 t)).add
      (hpow 5 120 t)).sub (Real.hasDerivAt_sin t)).congr_deriv
        (by dsimp [f3]; ring)
  have hd1 : ∀ t, HasDerivAt f1 (f2 t) t := fun t => by
    exact (((((Real.hasDerivAt_cos t).sub (hasDerivAt_const t (1:ℝ))).add
      (hpow 2 2 t)).sub (hpow 4 24 t)).add (hpow 6 720 t)).congr_deriv
        (by dsimp [f2]; ring)
  have hd0 : ∀ t, HasDerivAt f0 (f1 t) t := fun t => by
    exact (((((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
      (hpow 3 6 t)).sub (hpow 5 120 t)).add (hpow 7 5040 t)).congr_deriv
        (by dsimp [f1]; ring)
  have h7 : ∀ t, 0 ≤ t → 0 ≤ f7 t := fun t _ => sub_nonneg.mpr (Real.cos_le_one t)
  have h6 := nonneg_of_deriv_chain f6 f7 (by norm_num [f6]) hd6 h7
  have h5 := nonneg_of_deriv_chain f5 f6 (by norm_num [f5]) hd5 h6
  have h4 := nonneg_of_deriv_chain f4 f5 (by norm_num [f4]) hd4 h5
  have h3 := nonneg_of_deriv_chain f3 f4 (by norm_num [f3]) hd3 h4
  have h2 := nonneg_of_deriv_chain f2 f3 (by norm_num [f2]) hd2 h3
  have h1 := nonneg_of_deriv_chain f1 f2 (by norm_num [f1]) hd1 h2
  have h0 := nonneg_of_deriv_chain f0 f1 (by norm_num [f0]) hd0 h1 x hx
  dsimp [f0] at h0
  unfold sinc7
  nlinarith only [h0]

theorem sinc7_nonneg (x : ℝ) (hx : 0 ≤ x) (h2 : x ≤ 2) : 0 ≤ sinc7 x := by
  have hx2' := pow_le_pow_left₀ hx h2 2
  have hx2 : x^2 ≤ (4:ℝ) := by nlinarith only [hx2']
  have hh := mul_nonneg (show 0 ≤ x^4 by positivity) (show 0 ≤ 42-x^2 by linarith)
  unfold sinc7
  nlinarith only [hx2, hh]

theorem sinc7_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    sinc7 y ≤ sinc7 x := by
  have hy0 := hx.trans hxy
  have hx2 := pow_le_pow_left₀ hx hxy 2
  have hy2' := pow_le_pow_left₀ hy0 hy 2
  have hy2 : y^2 ≤ (4:ℝ) := by nlinarith only [hy2']
  have hbr : 0 ≤ (1/6:ℝ)-(x^2+y^2)/120+(x^4+x^2*y^2+y^4)/5040 := by
    nlinarith only [hx2,hy2,show 0 ≤ x^4+x^2*y^2+y^4 by positivity]
  have h := mul_nonneg (sub_nonneg.mpr hx2) hbr
  unfold sinc7
  nlinarith only [h]

theorem cosine_sinc_box (x u : ℝ) (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ 2) :
    2*x^2*(sinc7 u)^2 ≤ 1-Real.cos (2*x) := by
  have hs0 := sinc7_nonneg u (hx.trans hxu) hu
  have hs := mul_le_mul_of_nonneg_left (sinc7_antitone hx hxu hu) hx
  have h := hs.trans (sin_ge_sinc7 x hx)
  have hsq := pow_le_pow_left₀ (mul_nonneg hx hs0) h 2
  rw [Real.cos_two_mul]
  nlinarith only [hsq, Real.sin_sq_add_cos_sq x]

/-- The sharp universal per-bit omission payment is valid even at
arbitrarily wide strides and is independent of the frequency slab. -/
theorem logistic_variance_scaled (t : ℝ) (ht : 0 ≤ t) :
    variance (logistic t)*t^2 ≤ 9/16 := by
  have he1 : (8/3:ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have he2 : (64/9:ℝ) ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) he1 2
    norm_num at h ⊢
    exact h
  have hlin : t/2 ≤ Real.exp (t/2-1) := by
    linarith only [Real.add_one_le_exp (t/2-1)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) hlin 2
  have hprod := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (2:ℝ)).le
  have hexp : Real.exp (t/2-1)^2 * Real.exp 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hprod
  have htprod : (t/2)^2*Real.exp 2 ≤ Real.exp t := hprod
  have hlow := mul_le_mul_of_nonneg_left he2 (sq_nonneg (t/2))
  have htex : (16/9:ℝ)*t^2 ≤ Real.exp t := by
    nlinarith only [htprod,hlow]
  have hecancel : Real.exp t*Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_right htex (Real.exp_pos (-t)).le
  rw [hecancel] at hh
  have hlog : logistic t ≤ Real.exp (-t) := by
    unfold logistic
    apply (div_le_iff₀ (show 0 < 1+Real.exp t by positivity)).2
    nlinarith only [Real.exp_pos (-t),hecancel]
  have hv := (variance_le_prob (logistic t)).trans hlog
  have hmul := mul_le_mul_of_nonneg_right hv (sq_nonneg t)
  nlinarith only [hh,hmul]

theorem actual_angular_omission (d m : ℕ) (lam theta : ℝ) (lag : ℕ → ℕ)
    (hl : 0 < lam) (a : ℝ × ℝ)
    (ha : a ∈ actualBits (d+1) m (Real.exp (-lam)) lag) :
    angular theta a ≤ (9/32)*(theta/lam)^2 := by
  rw [actualBits_dyadic] at ha
  obtain ⟨hw,hp⟩ := dyadic_logistic m d 0 lam lag a ha
  obtain ⟨hp0,hp1,_⟩ := logistic_bounds (lam*a.2) (mul_nonneg hl.le hw)
  have hv := variance_nonneg' a.1 (by rw [hp]; exact hp0) (by rw [hp]; linarith)
  have hcos : 1-Real.cos (a.2*theta) ≤ (a.2*theta)^2/2 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := a.2*theta)]
  have hvscale : variance a.1*(lam*a.2)^2 ≤ 9/16 := by
    rw [hp]; exact logistic_variance_scaled _ (mul_nonneg hl.le hw)
  calc
    angular theta a ≤ variance a.1*((a.2*theta)^2/2) :=
      mul_le_mul_of_nonneg_left hcos hv
    _ = (variance a.1*(lam*a.2)^2/2)*(theta/lam)^2 := by
      field_simp [hl.ne']
    _ ≤ (9/32)*(theta/lam)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hvscale]) (sq_nonneg _)

/-- Pay omissions against the actual sum of angular costs, not its
group-minimum projection. -/
theorem actual_retained_full_angular (d m k : ℕ) (lam theta : ℝ)
    (lag : ℕ → ℕ) (hl : 0 < lam) :
    retained k (signedFactors (actualBits (d+1) m (Real.exp (-lam)) lag) theta) ≤
      Real.exp (-bitSum (angular theta) (actualBits (d+1) m (Real.exp (-lam)) lag)+
        (k:ℝ)*(9/32)*(theta/lam)^2) := by
  let bs := actualBits (d+1) m (Real.exp (-lam)) lag
  have hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    intro a ha
    dsimp [bs] at ha
    rw [actualBits_dyadic] at ha
    obtain ⟨hw,hp⟩ := dyadic_logistic m d 0 lam lag a ha
    obtain ⟨hp0,hp1,_⟩ := logistic_bounds (lam*a.2) (mul_nonneg hl.le hw)
    rw [hp]; exact ⟨hp0, by linarith⟩
  have h := retained_weight_payment bs theta 1 ((9/32)*(theta/lam)^2)
    (by norm_num) (by positivity) (angular theta) hp
    (fun a ha => ⟨actual_angular_omission d m lam theta lag hl a ha, by
      change Real.exp (-(angular theta a)) ≤ Real.exp (-1*angular theta a)
      simp⟩) k
  rw [signedFactors,signed_retained_eq]
  exact h.trans_eq (by dsimp [bs,bitSum]; congr 1; ring)

def original (lam B : ℝ) (i : ℕ) : ℝ :=
  if B*lam*(2:ℝ)^i ≤ 2 then
    2*variance (probability (levelTilt i (Real.exp (-lam))))*
      (sinc7 (B*lam*(2:ℝ)^i/2))^2 else 0

def merged (lam B : ℝ) (i : ℕ) : ℝ :=
  if B*lam*(2:ℝ)^i ≤ 2 then
    4*variance (probability ((levelTilt i (Real.exp (-lam)))^2))*
      (sinc7 (B*lam*(2:ℝ)^i))^2 else 0

/-- These are exactly the two real coefficients enclosed by the
outward rational sinc-box table. Levels outside the selected angular
cut contribute zero and may be discarded. -/
theorem angular_group_sinc (lam B theta : ℝ) (i : ℕ)
    (hl : 0 < lam) (ht : 0 ≤ theta) (hcut : theta ≤ B*lam) :
    ((2:ℝ)^i*theta)^2/2*original lam B i ≤
        2*angular theta (probability (levelTilt i (Real.exp (-lam))),(2:ℝ)^i) ∧
    ((2:ℝ)^i*theta)^2/2*merged lam B i ≤
        angular theta (probability ((levelTilt i (Real.exp (-lam)))^2),2*(2:ℝ)^i) := by
  let z := Real.exp (-lam)
  let w := (2:ℝ)^i
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htilt := levelTilt_range i z hz hz1
  have hp := probability_bounds (levelTilt i z) htilt.1.le
  have hq := probability_bounds ((levelTilt i z)^2) (sq_nonneg _)
  have hv := variance_nonneg' _ hp.1 hp.2
  have hv2 := variance_nonneg' _ hq.1 hq.2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have htheta : 0 ≤ w*theta := mul_nonneg hw ht
  have hb := mul_le_mul_of_nonneg_left hcut hw
  have hbw : w*theta ≤ B*lam*w := by nlinarith only [hb]
  change (w*theta)^2/2*original lam B i ≤ 2*angular theta
    (probability (levelTilt i z),w) ∧
    (w*theta)^2/2*merged lam B i ≤ angular theta
      (probability ((levelTilt i z)^2),2*w)
  unfold original merged
  change (w*theta)^2/2*(if B*lam*w ≤ 2 then
      2*variance (probability (levelTilt i z))*(sinc7 (B*lam*w/2))^2 else 0) ≤
      2*angular theta (probability (levelTilt i z),w) ∧
    (w*theta)^2/2*(if B*lam*w ≤ 2 then
      4*variance (probability ((levelTilt i z)^2))*(sinc7 (B*lam*w))^2 else 0) ≤
      angular theta (probability ((levelTilt i z)^2),2*w)
  by_cases hB : B*lam*w ≤ 2
  · simp only [ite_eq_left hB]
    have h1 := cosine_sinc_box (w*theta/2) (B*lam*w/2)
      (by positivity) (by linarith only [hbw]) (by linarith only [hB])
    have h2 := cosine_sinc_box (w*theta) (B*lam*w) htheta hbw hB
    rw [show 2*(w*theta/2)=w*theta by ring] at h1
    rw [show 2*(w*theta)=(2*w)*theta by ring] at h2
    have h1' := mul_le_mul_of_nonneg_left h1 hv
    have h2' := mul_le_mul_of_nonneg_left h2 hv2
    unfold angular
    constructor <;> dsimp only <;> nlinarith only [h1',h2']
  · simp only [ite_eq_right hB]
    simp only [mul_zero]
    exact ⟨mul_nonneg (by norm_num) (angular_nonneg _ _ hp.1 hp.2),
      angular_nonneg _ _ hq.1 hq.2⟩

def groupBase (d m : ℕ) (o g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*((2:ℝ)^i)^2/2*min (o i) (g i)

def groupExtra (d m : ℕ) (o g : ℕ → ℝ) (lag : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range d, ((levelRow i m:ℝ)-(lag i:ℝ))*((2:ℝ)^i)^2/2*
    max 0 (o i-g i)

private lemma group_recover (M L o g : ℝ) (hL : 0 ≤ L) (_hLM : L ≤ M) :
    M*min o g+(M-L)*max 0 (o-g) ≤ (M-L)*o+L*g := by
  by_cases h : o ≤ g
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    nlinarith only [mul_nonneg hL (sub_nonneg.mpr h)]
  · have h' : g ≤ o := le_of_not_ge h
    rw [min_eq_right h',max_eq_right (sub_nonneg.mpr h')]
    ring_nf
    rfl

/-- Transport any outward lower group coefficients from the sinc box
into the literal signed factor list, retaining all positive original
group differences under the actual CapOK support. -/
theorem actual_group_reserve (d m k : ℕ) (lam B theta : ℝ)
    (o g : ℕ → ℝ) (lag : ℕ → ℕ) (hl : 0 < lam)
    (ht : 0 ≤ theta) (hcut : theta ≤ B*lam) (hcap : CapOK (d+1) m lag)
    (ho : ∀ i < d+1, o i ≤ original lam B i)
    (hg : ∀ i < d+1, g i ≤ merged lam B i) :
    retained k (signedFactors (actualBits (d+1) m (Real.exp (-lam)) lag) theta) ≤
      Real.exp (-theta^2*(groupBase (d+1) m o g+groupExtra (d+1) m o g lag)+
        (k:ℝ)*(9/32)*(theta/lam)^2) := by
  let z := Real.exp (-lam)
  have h := actual_retained_full_angular d m k lam theta lag hl
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hs : theta^2*(groupBase (d+1) m o g+groupExtra (d+1) m o g lag) ≤
      bitSum (angular theta) (actualBits (d+1) m z lag) := by
    rw [groupBase,groupExtra,← Finset.sum_add_distrib,Finset.mul_sum,actual_bitSum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hL : lag i ≤ levelRow i m := by rw [levelRow_div]; exact hcap i hi'
    let M := (levelRow i m:ℝ)
    let L := (lag i:ℝ)
    let w := (2:ℝ)^i
    have hL0 : 0 ≤ L := by dsimp [L]; positivity
    have hLM : L ≤ M := by dsimp [L,M]; exact_mod_cast hL
    have hfac : 0 ≤ (w*theta)^2/2 := by positivity
    obtain ⟨h1,h2⟩ := angular_group_sinc lam B theta i hl ht hcut
    have ho' := (mul_le_mul_of_nonneg_left (ho i hi') hfac).trans h1
    have hg' := (mul_le_mul_of_nonneg_left (hg i hi') hfac).trans h2
    have hp := mul_le_mul_of_nonneg_left ho' (sub_nonneg.mpr hLM)
    have hq := mul_le_mul_of_nonneg_left hg' hL0
    have hr := mul_le_mul_of_nonneg_left (group_recover M L (o i) (g i) hL0 hLM) hfac
    push_cast [Nat.cast_sub hL]
    change theta^2*(M*w^2/2*min (o i) (g i)+(M-L)*w^2/2*max 0 (o i-g i)) ≤
      2*(M-L)*angular theta (probability (levelTilt i z),w)+
        L*angular theta (probability ((levelTilt i z)^2),2*w)
    nlinarith only [hp,hq,hr]
  change -bitSum (angular theta) (actualBits (d+1) m z lag)+
    (k:ℝ)*(9/32)*(theta/lam)^2 ≤ _
  linarith only [hs]

/-- The exact same conditional law averages the recovered damping.
No multiplication of marginal bounds is permitted or used. -/
theorem joint_group_reserve (d m k : ℕ) (lam B theta : ℝ)
    (o g : ℕ → ℝ) (hl : 0 < lam) (ht : 0 ≤ theta) (hcut : theta ≤ B*lam)
    (ho : ∀ i < d+1, o i ≤ original lam B i)
    (hg : ∀ i < d+1, g i ≤ merged lam B i) :
    jointExpect (d+1) m m 0 (Real.exp (-lam)) (fun l =>
      retained k (signedFactors (actualBits (d+1) m (Real.exp (-lam)) l) theta)) ≤
      jointExpect (d+1) m m 0 (Real.exp (-lam)) (fun l =>
        Real.exp (-theta^2*(groupBase (d+1) m o g+groupExtra (d+1) m o g l)+
          (k:ℝ)*(9/32)*(theta/lam)^2)) :=
  joint_mono_cap (d+1) m m 0 le_rfl (Real.exp (-lam)) (Real.exp_pos _).le _ _
    (fun l hcap => actual_group_reserve d m k lam B theta o g l hl ht hcut hcap ho hg)

#print axioms sin_ge_sinc7
#print axioms cosine_sinc_box
#print axioms logistic_variance_scaled
#print axioms actual_group_reserve
#print axioms joint_group_reserve

def lagFraction (m i : ℕ) (l : ℕ → ℕ) : ℝ :=
  (l i:ℝ)/(levelRow i m:ℝ)

lemma fraction_le_one (d m i : ℕ) (hi : i < d) (l : ℕ → ℕ)
    (hcap : CapOK d m l) : lagFraction m i l ≤ 1 := by
  have hL : l i ≤ levelRow i m := by rw [levelRow_div]; exact hcap i hi
  by_cases hM : levelRow i m = 0
  · simp [lagFraction,hM]
  · have hp : 0 < (levelRow i m:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hM
    unfold lagFraction
    exact (div_le_one hp).2 (by exact_mod_cast hL)

lemma groupExtra_fraction (d m : ℕ) (o g : ℕ → ℝ) (l : ℕ → ℕ)
    (hcap : CapOK d m l) :
    groupExtra d m o g l = ∑ i ∈ range d,
      ((levelRow i m:ℝ)*((2:ℝ)^i)^2/2*max 0 (o i-g i))*
        (1-lagFraction m i l) := by
  unfold groupExtra
  apply Finset.sum_congr rfl
  intro i hi
  have hL : l i ≤ levelRow i m := by
    rw [levelRow_div]; exact hcap i (Finset.mem_range.mp hi)
  by_cases hM : levelRow i m = 0
  · have hL0 : l i = 0 := by omega
    simp [lagFraction,hM,hL0]
  · have hp : (levelRow i m:ℝ) ≠ 0 := by exact_mod_cast hM
    unfold lagFraction
    field_simp [hp]

/-- The scalar comparisons in the fixed normalized-frequency table
are sufficient: no pointwise or stochastic damping hypotheses remain.
Zero-capacity levels cause no division problem, including when d is
larger than the minimum exhausting depth. -/
theorem actual_normalized_reserve (d m k : ℕ) (lam B theta V D : ℝ)
    (o g c : ℕ → ℝ) (l : ℕ → ℕ) (hl : 0 < lam) (hV : 0 < V)
    (ht : 0 ≤ theta) (hcut : theta ≤ B*lam) (hcap : CapOK (d+1) m l)
    (ho : ∀ i < d+1, o i ≤ original lam B i)
    (hg : ∀ i < d+1, g i ≤ merged lam B i)
    (hD : D*V+(k:ℝ)*(9/32)/lam^2 ≤ groupBase (d+1) m o g)
    (hc : ∀ i < d+1, c i*V ≤
      (levelRow i m:ℝ)*((2:ℝ)^i)^2/2*max 0 (o i-g i)) :
    retained k (signedFactors (actualBits (d+1) m (Real.exp (-lam)) l) theta) ≤
      Real.exp (-(theta*Real.sqrt V)^2*
        (D+∑ i ∈ range (d+1), c i*(1-lagFraction m i l))) := by
  apply (actual_group_reserve d m k lam B theta o g l hl ht hcut hcap ho hg).trans
  apply Real.exp_le_exp.mpr
  have he : V*(∑ i ∈ range (d+1), c i*(1-lagFraction m i l)) ≤
      groupExtra (d+1) m o g l := by
    rw [groupExtra_fraction (d+1) m o g l hcap,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 := mul_le_mul_of_nonneg_right (hc i hi')
      (sub_nonneg.mpr (fraction_le_one (d+1) m i hi' l hcap))
    calc
      V*(c i*(1-lagFraction m i l)) =
          (c i*V)*(1-lagFraction m i l) := by ring
      _ ≤ _ := h1
  have hsum : V*(D+∑ i ∈ range (d+1), c i*(1-lagFraction m i l)) ≤
      groupBase (d+1) m o g+groupExtra (d+1) m o g l-(k:ℝ)*(9/32)/lam^2 := by
    linarith only [hD,he]
  have hp := mul_le_mul_of_nonneg_left hsum (sq_nonneg theta)
  rw [mul_pow,Real.sq_sqrt hV.le]
  have hcorr : (k:ℝ)*(9/32)*(theta/lam)^2 =
      theta^2*((k:ℝ)*(9/32)/lam^2) := by field_simp [hl.ne']
  rw [hcorr]
  nlinarith only [hp]

/-- Exact signed Taylor weights, as used in the rational tables. -/
def cubicWeight (a : ℝ × ℝ) : ℝ :=
  variance a.1*|1-2*a.1| * |a.2|^3

def fourthWeight (a : ℝ × ℝ) : ℝ :=
  fourthCost (variance a.1)*a.2^4

def maxMoment (d m : ℕ) (z : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*
    max (2*f (probability (levelTilt i z),(2:ℝ)^i))
      (f (probability ((levelTilt i z)^2),2*(2:ℝ)^i))

theorem actual_maxMoment (d m : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hcap : CapOK d m l) (f : ℝ × ℝ → ℝ) :
    bitSum f (actualBits d m z l) ≤ maxMoment d m z f := by
  rw [actual_bitSum,maxMoment]
  apply Finset.sum_le_sum
  intro i hi
  have hL : l i ≤ levelRow i m := by
    rw [levelRow_div]; exact hcap i (Finset.mem_range.mp hi)
  let A := f (probability (levelTilt i z),(2:ℝ)^i)
  let B := f (probability ((levelTilt i z)^2),2*(2:ℝ)^i)
  let M := (levelRow i m:ℝ)
  let L := (l i:ℝ)
  have hLM : L ≤ M := by dsimp [L,M]; exact_mod_cast hL
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (2*A) B) (sub_nonneg.mpr hLM)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (2*A) B) hL0
  push_cast [Nat.cast_sub hL]
  change 2*(M-L)*A+L*B ≤ M*max (2*A) B
  nlinarith only [h1,h2]

theorem sumI_exact_weight (bs : List (ℝ × ℝ)) (theta : ℝ) (ht : 0 ≤ theta) :
    sumI (signedFactors bs theta) = theta^3/6*bitSum cubicWeight bs := by
  induction bs with
  | nil => simp [signedFactors,sumI,bitSum]
  | cons a bs ih =>
    change variance a.1*|1-2*a.1| * |a.2*theta|^3/6+
      sumI (signedFactors bs theta) =
      theta^3/6*(cubicWeight a+bitSum cubicWeight bs)
    rw [ih,abs_mul,abs_of_nonneg ht,mul_pow]
    unfold cubicWeight
    ring

theorem sumE_exact_weight (bs : List (ℝ × ℝ)) (theta : ℝ) :
    sumE (signedFactors bs theta) = theta^4/24*bitSum fourthWeight bs := by
  induction bs with
  | nil => simp [signedFactors,sumE,bitSum]
  | cons a bs ih =>
    change fourthCost (variance a.1)*(a.2*theta)^4/24+
      sumE (signedFactors bs theta) =
      theta^4/24*(fourthWeight a+bitSum fourthWeight bs)
    rw [ih]
    unfold fourthWeight
    ring

def recovered (d m : ℕ) (V D theta : ℝ) (c : ℕ → ℝ) (l : ℕ → ℕ) : ℝ :=
  Real.exp (-(theta*Real.sqrt V)^2*
    (D+∑ i ∈ range d, c i*(1-lagFraction m i l)))

/-- This is the signed, not absolute-value, path error. The
displacement and angular damping are still multiplied *inside* the
same law. B3 and B4 are deterministic outward max-group sums. -/
theorem actual_signed_recovered_error (d m : ℕ) (lam B theta V D B3 B4 : ℝ)
    (o g c : ℕ → ℝ) (l : ℕ → ℕ) (hl : 0 < lam) (hV : 0 < V)
    (ht : 0 ≤ theta) (hcut : theta ≤ B*lam) (hsmall : theta ≤ 9*lam/32)
    (hcap : CapOK (d+1) m l)
    (ho : ∀ i < d+1, o i ≤ original lam B i)
    (hg : ∀ i < d+1, g i ≤ merged lam B i)
    (hD : D*V+2*(9/32)/lam^2 ≤ groupBase (d+1) m o g)
    (hc : ∀ i < d+1, c i*V ≤
      (levelRow i m:ℝ)*((2:ℝ)^i)^2/2*max 0 (o i-g i))
    (h3 : maxMoment (d+1) m (Real.exp (-lam)) cubicWeight ≤ B3)
    (h4 : maxMoment (d+1) m (Real.exp (-lam)) fourthWeight ≤ B4) :
    signedPathError (d+1) m lam theta l ≤
      recovered (d+1) m V D theta c l *
        (B4*theta^4/24+(B3*theta^3/6)^2/2+
          (theta/lam)*max 0 (lam*meanLoss (d+1) (Real.exp (-lam)) l-4)*
            (B3*theta^3/6)) := by
  let z := Real.exp (-lam)
  let bs := actualBits (d+1) m z l
  let fs := signedFactors bs theta
  let R := recovered (d+1) m V D theta c l
  let T := B3*theta^3/6
  let U := B4*theta^4/24
  let X := (theta/lam)*max 0 (lam*meanLoss (d+1) z l-4)
  have hv : ∀ f ∈ fs, Valid f := fun f hf =>
    (actual_valid_signed d m lam theta l hl ht hsmall f hf).1
  have hR2 : retained 2 fs ≤ R := by
    exact actual_normalized_reserve d m 2 lam B theta V D o g c l hl hV ht hcut hcap ho hg
      (by simpa using hD) hc
  have hR1 := (retained_mono fs hv 1).trans hR2
  have hR0 : 0 ≤ R := by dsimp [R,recovered]; positivity
  have hraw := raw_nonneg fs hv
  have hT : sumI fs ≤ T := by
    change sumI (signedFactors bs theta) ≤ T
    rw [sumI_exact_weight bs theta ht]
    have h := (actual_maxMoment (d+1) m z l hcap cubicWeight).trans h3
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ theta^3/6 by positivity)
    dsimp [bs,T] at *
    nlinarith only [hh]
  have hU : sumE fs ≤ U := by
    change sumE (signedFactors bs theta) ≤ U
    rw [sumE_exact_weight]
    have h := (actual_maxMoment (d+1) m z l hcap fourthWeight).trans h4
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ theta^4/24 by positivity)
    dsimp [bs,U] at *
    nlinarith only [hh]
  have hpair : pairI fs ≤ T^2/2 := by
    have hh := OuterUnconditionalCurvature.pairI_le_half_sumI_sq fs hv
    have hs := pow_le_pow_left₀ hraw.1 hT 2
    linarith only [hh,hs]
  have he := mul_le_mul hR1 hU hraw.2.1 hR0
  have hp := mul_le_mul hR2 hpair hraw.2.2 hR0
  have hi := mul_le_mul hR1 hT hraw.1 hR0
  have hX : 0 ≤ X := by
    change 0 ≤ (theta/lam)*max 0 (lam*meanLoss (d+1) z l-4)
    exact mul_nonneg (div_nonneg ht hl.le)
      (le_max_left 0 (lam*meanLoss (d+1) z l-4))
  have hx := mul_le_mul_of_nonneg_left hi hX
  change retained 1 fs*sumE fs+retained 2 fs*pairI fs+
    X*(retained 1 fs*sumI fs) ≤ R*(U+T^2/2+X*T)
  nlinarith only [he,hp,hx]

/-- Actual source low-frequency lower bound with the explicit
recovered reserve. Only scalar table comparisons remain; there is
no free signed-curve or per-path damping premise. -/
theorem source_signed_recovered_lower (d m k : ℕ) (lam B theta V D B3 B4 : ℝ)
    (o g c : ℕ → ℝ) (hd : m < 2^(d+1)) (hl : 0 < lam) (hV : 0 < V)
    (ht : 0 ≤ theta) (hcut : theta ≤ B*lam) (hsmall : theta ≤ 9*lam/32)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam))-4/lam)
    (ho : ∀ i < d+1, o i ≤ original lam B i)
    (hg : ∀ i < d+1, g i ≤ merged lam B i)
    (hD : D*V+2*(9/32)/lam^2 ≤ groupBase (d+1) m o g)
    (hc : ∀ i < d+1, c i*V ≤
      (levelRow i m:ℝ)*((2:ℝ)^i)^2/2*max 0 (o i-g i))
    (h3 : maxMoment (d+1) m (Real.exp (-lam)) cubicWeight ≤ B3)
    (h4 : maxMoment (d+1) m (Real.exp (-lam)) fourthWeight ≤ B4) :
    mixGaussian (d+1) m (Real.exp (-lam)) theta k -
      jointExpect (d+1) m m 0 (Real.exp (-lam)) (fun l =>
        recovered (d+1) m V D theta c l *
          (B4*theta^4/24+(B3*theta^3/6)^2/2+
            (theta/lam)*max 0 (lam*meanLoss (d+1) (Real.exp (-lam)) l-4)*
              (B3*theta^3/6))) ≤
      ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta := by
  have h := actual_source_signed_lower d m lam theta k hd hl ht hsmall hk
  have hp := joint_mono_cap (d+1) m m 0 le_rfl (Real.exp (-lam)) (Real.exp_pos _).le
    (signedPathError (d+1) m lam theta)
    (fun l => recovered (d+1) m V D theta c l *
      (B4*theta^4/24+(B3*theta^3/6)^2/2+
        (theta/lam)*max 0 (lam*meanLoss (d+1) (Real.exp (-lam)) l-4)*
          (B3*theta^3/6)))
    (fun l hcap => actual_signed_recovered_error d m lam B theta V D B3 B4
      o g c l hl hV ht hcut hsmall hcap ho hg hD hc h3 h4)
  linarith only [h,hp]

#print axioms actual_normalized_reserve
#print axioms source_signed_recovered_lower

/-- The outward variance and upper stride endpoints imply the exact
coefficient comparisons used by actual_group_reserve. -/
theorem angular_box_coeff (lam B tu vl vl2 o g : ℝ) (i : ℕ)
    (hl : 0 < lam) (hB : 0 ≤ B)
    (ht : lam*(2:ℝ)^i ≤ tu) (hcut : B*tu ≤ 2)
    (hv0 : 0 ≤ vl) (hv20 : 0 ≤ vl2)
    (hv : vl ≤ variance (probability (levelTilt i (Real.exp (-lam)))))
    (hv2 : vl2 ≤ variance (probability ((levelTilt i (Real.exp (-lam)))^2)))
    (ho : o ≤ 2*vl*(sinc7 (B*tu/2))^2)
    (hg : g ≤ 4*vl2*(sinc7 (B*tu))^2) :
    o ≤ original lam B i ∧ g ≤ merged lam B i := by
  have hlow : 0 ≤ B*lam*(2:ℝ)^i := by positivity
  have hb := mul_le_mul_of_nonneg_left ht hB
  have hupper : B*lam*(2:ℝ)^i ≤ B*tu := by nlinarith only [hb]
  have hcut' := hupper.trans hcut
  have h1 := sinc7_antitone (show 0 ≤ B*lam*(2:ℝ)^i/2 by positivity)
    (show B*lam*(2:ℝ)^i/2 ≤ B*tu/2 by linarith)
    (show B*tu/2 ≤ 2 by linarith)
  have h2 := sinc7_antitone hlow hupper hcut
  have h1p := sinc7_nonneg (B*tu/2) (by linarith) (by linarith)
  have h2p := sinc7_nonneg (B*tu) (hlow.trans hupper) hcut
  have hs1 := pow_le_pow_left₀ h1p h1 2
  have hs2 := pow_le_pow_left₀ h2p h2 2
  have ha := mul_le_mul hv hs1 (sq_nonneg _) (hv0.trans hv)
  have hb' := mul_le_mul hv2 hs2 (sq_nonneg _) (hv20.trans hv2)
  unfold original merged
  simp only [ite_eq_left hcut']
  constructor <;> nlinarith only [ho,hg,ha,hb']

/-- Actual floor capacity, uniform in the row and depth. This is the
source of the factor t_lower*(1-t_upper/N0) in the rational table. -/
theorem normalized_floor_payment (m i : ℕ) (lam N0 tl tu : ℝ)
    (hl : 0 < lam) (hN0 : 0 < N0) (hN : N0 ≤ (m:ℝ)*lam)
    (_htl0 : 0 ≤ tl) (htl : tl ≤ lam*(2:ℝ)^i)
    (htu : lam*(2:ℝ)^i ≤ tu) (hu : tu ≤ N0) :
    ((m:ℝ)*lam)*(tl*(1-tu/N0)) ≤
      lam^2*(levelRow i m:ℝ)*((2:ℝ)^i)^2 := by
  let w := (2:ℝ)^i
  let t := lam*w
  let N := (m:ℝ)*lam
  have hw : 0 < w := by dsimp [w]; positivity
  have ht : 0 < t := mul_pos hl hw
  have hNpos : 0 < N := hN0.trans_le hN
  have htu0 : 0 ≤ tu := ht.le.trans htu
  have hdiv0 : 0 ≤ tu/N0 := div_nonneg htu0 hN0.le
  have hdiv1 : tu/N0 ≤ 1 := (div_le_one hN0).2 hu
  have h1 := mul_le_mul_of_nonneg_right hN hdiv0
  have heq : N0*(tu/N0) = tu := by field_simp [hN0.ne']
  rw [heq] at h1
  have hr : N*(1-tu/N0) ≤ N-t := by linarith only [h1,htu]
  have hnn : 0 ≤ N*(1-tu/N0) := mul_nonneg hNpos.le (sub_nonneg.mpr hdiv1)
  have h2 := mul_le_mul_of_nonneg_right htl hnn
  have h3 := mul_le_mul_of_nonneg_left hr ht.le
  have hcap : (m:ℝ)-w ≤ (levelRow i m:ℝ)*w := by
    rw [levelRow_div]
    let a : ℕ := 2^i
    have ha : 0 < a := by dsimp [a]; positivity
    have h : m/a*a+m%a = m := by simpa [Nat.mul_comm] using Nat.div_add_mod m a
    have hmod := Nat.mod_lt m ha
    have he : ((m/a:ℕ):ℝ)*(a:ℝ)+(m%a:ℕ) = (m:ℝ) := by exact_mod_cast h
    have hm : ((m%a:ℕ):ℝ) < (a:ℝ) := by exact_mod_cast hmod
    have haw : (a:ℝ) = w := by dsimp [a,w]; push_cast; rfl
    rw [haw] at he hm
    change (m:ℝ)-w ≤ ((m/a:ℕ):ℝ)*w
    linarith only [he,hm]
  have h4 := mul_le_mul_of_nonneg_right hcap (show 0 ≤ lam^2*w by positivity)
  change N*(tl*(1-tu/N0)) ≤ lam^2*(levelRow i m:ℝ)*w^2
  dsimp [N,t] at *
  nlinarith only [h2,h3,h4]

/-- Table-to-source normalized angular payment. Coefficients a_i can
be zero for omitted levels; for selected levels use normalized_floor_payment.
This discharges both hD and hc in actual_normalized_reserve directly
from outward scalar sums and the reference upper variance. -/
theorem scalar_table_transport (d m k : ℕ) (lam N0 V vu D : ℝ)
    (o g c a : ℕ → ℝ) (hl : 0 < lam) (hN0 : 0 < N0)
    (hN : N0 ≤ (m:ℝ)*lam) (hV : lam^2*V ≤ (m:ℝ)*lam*vu)
    (hD0 : 0 ≤ D)
    (ho : ∀ i < d, 0 ≤ o i) (hg : ∀ i < d, 0 ≤ g i)
    (hc0 : ∀ i < d, 0 ≤ c i)
    (ha : ∀ i < d, (m:ℝ)*lam*a i ≤ lam^2*(levelRow i m:ℝ)*((2:ℝ)^i)^2)
    (hbase : D*vu+(k:ℝ)*(9/32)/N0 ≤
      ∑ i ∈ range d, a i*min (o i) (g i)/2)
    (hextra : ∀ i < d, c i*vu ≤ a i*max 0 (o i-g i)/2) :
    D*V+(k:ℝ)*(9/32)/lam^2 ≤ groupBase d m o g ∧
      ∀ i < d, c i*V ≤
        (levelRow i m:ℝ)*((2:ℝ)^i)^2/2*max 0 (o i-g i) := by
  let N := (m:ℝ)*lam
  have hNpos : 0 < N := hN0.trans_le hN
  have hs : N*(∑ i ∈ range d, a i*min (o i) (g i)/2) ≤
      lam^2*groupBase d m o g := by
    rw [groupBase,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hh := mul_le_mul_of_nonneg_right (ha i hi')
      (show 0 ≤ min (o i) (g i)/2 by
        exact div_nonneg (le_min (ho i hi') (hg i hi')) (by norm_num))
    dsimp [N]
    nlinarith only [hh]
  have hh := mul_le_mul_of_nonneg_left hbase hNpos.le
  have hdV := mul_le_mul_of_nonneg_left hV hD0
  have hq0 : 0 ≤ (k:ℝ)*(9/32)/N0 := by positivity
  have hq := mul_le_mul_of_nonneg_right hN hq0
  have hcancel : N0*((k:ℝ)*(9/32)/N0) = (k:ℝ)*(9/32) := by
    field_simp [hN0.ne']
  rw [hcancel] at hq
  constructor
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hl)).1
    have hcancel2 : lam^2*((k:ℝ)*(9/32)/lam^2) = (k:ℝ)*(9/32) := by
      field_simp [hl.ne']
    dsimp [N] at *
    nlinarith only [hs,hh,hdV,hq,hcancel2]
  · intro i hi
    have h1 := mul_le_mul_of_nonneg_left hV (hc0 i hi)
    have h2 := mul_le_mul_of_nonneg_left (hextra i hi) hNpos.le
    have h3 := mul_le_mul_of_nonneg_right (ha i hi)
      (show 0 ≤ max 0 (o i-g i)/2 by positivity)
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hl)).1
    dsimp [N] at *
    nlinarith only [h1,h2,h3]

/-- The whole middle arc uses the same recovered law with zero
omissions. No signed low-arc hypothesis is used here. -/
theorem source_abs_recovered (d m k : ℕ) (lam B theta V D : ℝ)
    (o g c : ℕ → ℝ) (hd : m < 2^(d+1)) (hl : 0 < lam) (hV : 0 < V)
    (ht : 0 ≤ theta) (hcut : theta ≤ B*lam)
    (ho : ∀ i < d+1, o i ≤ original lam B i)
    (hg : ∀ i < d+1, g i ≤ merged lam B i)
    (hD : D*V ≤ groupBase (d+1) m o g)
    (hc : ∀ i < d+1, c i*V ≤
      (levelRow i m:ℝ)*((2:ℝ)^i)^2/2*max 0 (o i-g i)) :
    |ExactFourier.phase (numB (2*m)) (Real.exp (-lam)) k theta| ≤
      jointExpect (d+1) m m 0 (Real.exp (-lam)) (recovered (d+1) m V D theta c) := by
  let z := Real.exp (-lam)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [← jointPhase_eq (d+1) m hd z hz.le k theta,jointPhase_rotated (d+1) m z theta k hz.le]
  apply joint_abs_cap (d+1) m z hz.le
  intro l hcap
  let bs := actualBits (d+1) m z l
  let fs := factors bs theta
  have hlag : ∀ j ≤ d, l j ≤ m/2^j := fun j hj => hcap j (Nat.lt_succ_of_le hj)
  have hbs : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    dsimp [bs]
    rw [actualBits_dyadic]
    exact path_probs _ (dyadic_layers_ok m d 0 z l hz.le hz1 hlag (Nat.zero_le _))
  have hv : ∀ f ∈ fs, Valid f := by
    intro f hf
    dsimp [fs,factors] at hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact valid_bernoulli a.1 (a.2*theta) (hbs a ha).1 (hbs a ha).2
  have hvf := valid_fold fs hv
  let phi := (bitsMean bs-(k:ℝ))*theta
  have hrot : |rotated bs theta (k:ℝ)| ≤ retained 0 fs := by
    change |Real.cos phi*((fs.map toComplex).prod).re-
      Real.sin phi*((fs.map toComplex).prod).im| ≤ retained 0 fs
    rw [← complex_fold,← damp_fold]
    change |Real.cos phi*(RetainedFourier.fold fs).re-
      Real.sin phi*(RetainedFourier.fold fs).im| ≤ (RetainedFourier.fold fs).damp
    have hnorm := hvf.2.1
    have hcs : (Real.cos phi*(RetainedFourier.fold fs).re-
        Real.sin phi*(RetainedFourier.fold fs).im)^2 ≤
        (Real.cos phi^2+Real.sin phi^2)*
          ((RetainedFourier.fold fs).re^2+(RetainedFourier.fold fs).im^2) := by
      nlinarith only [sq_nonneg (Real.cos phi*(RetainedFourier.fold fs).im+
        Real.sin phi*(RetainedFourier.fold fs).re)]
    rw [Real.cos_sq_add_sin_sq,one_mul] at hcs
    exact abs_le_of_sq_le_sq (hcs.trans hnorm) hvf.1
  have hR := actual_normalized_reserve d m 0 lam B theta V D o g c l hl hV ht hcut hcap ho hg
    (by simpa using hD) hc
  rw [signedFactors,signed_retained_eq] at hR
  exact hrot.trans hR

#print axioms normalized_floor_payment
#print axioms scalar_table_transport
#print axioms source_abs_recovered

end
end Swarm.BBFM7.LiteralAngularSinc
