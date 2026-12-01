import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! The literal angular lower reserve used by the small-tilt fixed-s
certificate. Unlike the group-minimum-only reserve, this retains every
original-group payment simultaneously. The seventh-order sinc bound and
all-stride omission payment are proved analytically; no independence
or free damping assumption is used. The remaining inputs of the final
transport are scalar inequalities for the outward coefficient table. -/

open Finset Set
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
  have hx2 : x^2 ≤ (4:ℝ) := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h2), sq_nonneg (x-2)]
  have hh := mul_nonneg (show 0 ≤ x^4 by positivity) (show 0 ≤ 42-x^2 by linarith)
  unfold sinc7
  nlinarith only [hx2, hh]

theorem sinc7_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    sinc7 y ≤ sinc7 x := by
  have hy0 := hx.trans hxy
  have hx2 := pow_le_pow_left₀ hx hxy 2
  have hy2 : y^2 ≤ (4:ℝ) := by nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy), sq_nonneg (y-2)]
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
    rw [pow_two, ← Real.exp_add] at h
    norm_num at h ⊢
    exact h
  have hlin : t/2 ≤ Real.exp (t/2-1) := by
    linarith only [Real.add_one_le_exp (t/2-1)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) hlin 2
  have hprod := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (2:ℝ)).le
  rw [pow_two (Real.exp (t/2-1)), ← Real.exp_add, ← Real.exp_add] at hprod
  have htprod : (t/2)^2*Real.exp 2 ≤ Real.exp t := by
    convert hprod using 1 <;> ring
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
      field_simp [hl.ne'] <;> ring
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
  · rw [if_pos hB, if_pos hB]
    have h1 := cosine_sinc_box (w*theta/2) (B*lam*w/2)
      (by positivity) (by linarith only [hbw]) (by linarith only [hB])
    have h2 := cosine_sinc_box (w*theta) (B*lam*w) htheta hbw hB
    rw [show 2*(w*theta/2)=w*theta by ring] at h1
    rw [show 2*(w*theta)=(2*w)*theta by ring] at h2
    have h1' := mul_le_mul_of_nonneg_left h1 hv
    have h2' := mul_le_mul_of_nonneg_left h2 hv2
    unfold angular
    constructor <;> dsimp only <;> nlinarith only [h1',h2']
  · rw [if_neg hB, if_neg hB]
    simp only [mul_zero]
    exact ⟨mul_nonneg (by norm_num) (angular_nonneg _ _ hp.1 hp.2),
      angular_nonneg _ _ hq.1 hq.2⟩

def groupBase (d m : ℕ) (o g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*((2:ℝ)^i)^2/2*min (o i) (g i)

def groupExtra (d m : ℕ) (o g : ℕ → ℝ) (lag : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range d, ((levelRow i m:ℝ)-(lag i:ℝ))*((2:ℝ)^i)^2/2*
    max 0 (o i-g i)

private lemma group_recover (M L o g : ℝ) (hL : 0 ≤ L) (hLM : L ≤ M) :
    M*min o g+(M-L)*max 0 (o-g) ≤ (M-L)*o+L*g := by
  by_cases h : o ≤ g
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    nlinarith only [mul_nonneg hL (sub_nonneg.mpr h)]
  · have h' : g ≤ o := le_of_not_ge h
    rw [min_eq_right h',max_eq_right (sub_nonneg.mpr h')]
    ring_nf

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

end
end Swarm.BBFM7.LiteralAngularSinc
