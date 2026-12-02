import Swarm.Contributions.BBFM7DirectedDeficitArithmetic

/-! The exact signed-square payment used by DirectedScalarReplay.dominator.
In particular the signed square is not a monotone payoff. First use the
monotone majorant max(16,(x-4)^2), and only then the actual first and
second moments of the independent clipped comparison. -/

namespace Swarm.BBFM7.ClippedDeficitPayment

open ClippedGeometricLaw DirectedExp DirectedScalarReplay
open ExcessDecoder

noncomputable section

variable (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)

lemma clipJoint_nonneg (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (f : (ℕ → ℕ) → ℝ) (hf : ∀ e, 0 ≤ f e) :
    0 ≤ clipJoint d r K f := by
  have h := clipJoint_mono d r K hr hr1 (fun _ => 0) f hf
  rw [clipJoint_const] at h
  exact h

lemma clipJoint_cs (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (f g : (ℕ → ℕ) → ℝ) :
    (clipJoint d r K (fun e => f e*g e))^2 ≤
      clipJoint d r K (fun e => (f e)^2)*clipJoint d r K (fun e => (g e)^2) := by
  let A := clipJoint d r K (fun e => (f e)^2)
  let B := clipJoint d r K (fun e => f e*g e)
  let C := clipJoint d r K (fun e => (g e)^2)
  have hA : 0 ≤ A := clipJoint_nonneg d r K hr hr1 _ (fun e => sq_nonneg _)
  have hquad (t : ℝ) : 0 ≤ A*t^2+2*B*t+C := by
    have h := clipJoint_nonneg d r K hr hr1
      (fun e => (t*f e+g e)^2) (fun e => sq_nonneg _)
    have he : (fun e => (t*f e+g e)^2) = (fun e =>
        1*(t^2*(f e)^2+(2*t)*(f e*g e)+0)+1*(g e)^2+0) := by
      funext e
      ring
    rw [he, clipJoint_linear, clipJoint_linear] at h
    simp only [one_mul, add_zero] at h
    dsimp [A,B,C]
    linarith only [h]
  change B^2 ≤ A*C
  by_cases h0 : A=0
  · have hB : B=0 := by
      by_contra hn
      have h := hquad (-(C+1)/(2*B))
      have he : 2*B*(-(C+1)/(2*B))=-(C+1) := by
        field_simp [hn]
      rw [h0, zero_mul, zero_add, he] at h
      linarith
    rw [h0,hB]
    norm_num
  · have h := mul_nonneg hA (hquad (-B/A))
    have he : A*(A*(-B/A)^2+2*B*(-B/A)+C)=A*C-B^2 := by
      field_simp [h0]
      ring
    rw [he] at h
    linarith only [h]

/-- Use arbitrary outward square-root witness T, so this lemma applies
to the exact rational T computed by the executable checker. -/
theorem clip_abs_product_le (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (f g : (ℕ → ℕ) → ℝ) (A B T : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hT : 0 ≤ T) (hf : clipJoint d r K (fun e => (f e)^2) ≤ A)
    (hg : clipJoint d r K (fun e => (g e)^2) ≤ B) (hAB : A*B ≤ T^2) :
    clipJoint d r K (fun e => |f e*g e|) ≤ T := by
  have h := clipJoint_cs d r K hr hr1 (fun e => |f e|) (fun e => |g e|)
  simp only [sq_abs, ← abs_mul] at h
  have h0 := clipJoint_nonneg d r K hr hr1 _ (fun e => sq_nonneg (g e))
  have hh := (mul_le_mul hf hg h0 hA).trans hAB
  have hs := h.trans hh
  by_contra! hbad
  have hp := mul_pos (sub_pos.mpr hbad)
    (show 0 < clipJoint d r K (fun e => |f e*g e|)+T by linarith)
  nlinarith only [hp,hs]

lemma square_interval (l u x s : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    (x-s)^2 ≤ max ((l-s)^2) ((u-s)^2) := by
  by_cases h : x ≤ s
  · have hp := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2*s-l-x by linarith)
    have hq : (x-s)^2 ≤ (l-s)^2 := by nlinarith only [hp]
    exact hq.trans (le_max_left _ _)
  · have hp := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u+x-2*s by linarith)
    have hq : (x-s)^2 ≤ (u-s)^2 := by nlinarith only [hp]
    exact hq.trans (le_max_right _ _)

lemma signedEnvelope_eq (x : ℝ) :
    signedEnvelope x = 16+(x*(x-8)+|x*(x-8)|)/2 := by
  unfold signedEnvelope
  by_cases h : 0 ≤ x*(x-8)
  · rw [abs_of_nonneg h, max_eq_right (by nlinarith only [h])]
    ring
  · have hn : x*(x-8) ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos hn, max_eq_left (by nlinarith only [hn])]
    ring

lemma adverse_eq (x : ℝ) : adverse x = (x-4+|x-4|)/2 := by
  unfold adverse
  by_cases h : 0 ≤ x-4
  · rw [max_eq_right h, abs_of_nonneg h]
    ring
  · have hn : x-4 ≤ 0 := le_of_not_ge h
    rw [max_eq_left hn, abs_of_nonpos hn]
    ring

lemma adverseSquare_le (x : ℝ) : adverseSquare x ≤ (x-4)^2 := by
  unfold adverseSquare adverse
  by_cases h : 0 ≤ x-4
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h), zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _

/-- Literal final scalar computation of dominator at S=4, prior to
the fine/coarse residual payment. -/
def roundedPay (ml mh v : ℚ) : ℚ × ℚ × ℚ :=
  let e2 := up (v+mh*mh)
  let d2 := up (v+max ((ml-8)^2) ((mh-8)^2))
  let cross := up (v+max ((ml-4)^2) ((mh-4)^2)-16)
  let A2 := up (16+(cross+sqrtUp (e2*d2))/2)
  let Ap := sqrtUp (v+max ((ml-4)^2) ((mh-4)^2))
  (sqrtUp A2,max 0 ((mh-4+Ap)/2),Ap)

private lemma cast_le_up (q : ℚ) : (q : ℝ) ≤ (up q : ℝ) := by
  exact_mod_cast le_up q

lemma cast_up_bound (q : ℚ) (x : ℝ) (h : x = (q:ℝ)) :
    x ≤ (up q:ℝ) := by
  rw [h]
  exact Rat.cast_mono (le_up q)

set_option maxHeartbeats 4000000 in
/-- All three exact rounded scalar outputs bound their corresponding
comparison payoffs. No assumed upper bound on a signed moment remains:
the sole inputs are outward mean endpoints and variance, obtained by
the actual clipped product law in the preceding module. -/
theorem roundedPay_sound (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (c : ℕ → ℝ) (x : ℝ) (ml mh v : ℚ)
    (hl0 : 0 ≤ ml) (hV0 : 0 ≤ v)
    (hml : (ml:ℝ) ≤ x+totalMean d r K c)
    (hmh : x+totalMean d r K c ≤ (mh:ℝ))
    (hvar : totalVar d r K c ≤ (v:ℝ)) :
    Real.sqrt (affineEval d r K c x signedEnvelope) ≤ ((roundedPay ml mh v).1:ℝ) ∧
    affineEval d r K c x adverse ≤ ((roundedPay ml mh v).2.1:ℝ) ∧
    Real.sqrt (affineEval d r K c x adverseSquare) ≤ ((roundedPay ml mh v).2.2:ℝ) := by
  let Z := score d c x
  let mu := x+totalMean d r K c
  let V := totalVar d r K c
  let e2 := up (v+mh*mh)
  let d2 := up (v+max ((ml-8)^2) ((mh-8)^2))
  let cross := up (v+max ((ml-4)^2) ((mh-4)^2)-16)
  let A2 := up (16+(cross+sqrtUp (e2*d2))/2)
  let Ap := sqrtUp (v+max ((ml-4)^2) ((mh-4)^2))
  let P4 := v+max ((ml-4)^2) ((mh-4)^2)
  have hmean : clipJoint d r K Z = mu := by
    have h := affine_first d r K c x
    rw [affineEval_eq] at h
    exact h
  have hs (S : ℝ) : clipJoint d r K (fun e => (Z e-S)^2) = (mu-S)^2+V := by
    have h := affine_shifted_second d r K c x S
    rw [affineEval_eq] at h
    exact h
  have hmlR : (0:ℝ) ≤ ml := by exact_mod_cast hl0
  have hmu : 0 ≤ mu := hmlR.trans hml
  have hmu2 := pow_le_pow_left₀ hmu hmh 2
  have hE : clipJoint d r K (fun e => (Z e)^2) ≤ (e2:ℝ) := by
    have h := hs 0
    simp only [sub_zero] at h
    rw [h]
    have hu : (v:ℝ)+(mh:ℝ)^2 ≤ (e2:ℝ) := by
      have hh := cast_le_up (v+mh*mh)
      push_cast at hh
      simpa only [pow_two] using hh
    linarith only [hmu2,hvar,hu]
  have hD : clipJoint d r K (fun e => (Z e-8)^2) ≤ (d2:ℝ) := by
    rw [hs 8]
    have h := square_interval (ml:ℝ) (mh:ℝ) mu 8 hml hmh
    have hu : (v:ℝ)+max (((ml:ℝ)-8)^2) (((mh:ℝ)-8)^2) ≤ (d2:ℝ) := by
      have hh := cast_le_up (v+max ((ml-8)^2) ((mh-8)^2))
      push_cast [Rat.cast_max] at hh
      exact hh
    linarith only [h,hvar,hu]
  have hP : clipJoint d r K (fun e => (Z e-4)^2) ≤ (P4:ℝ) := by
    rw [hs 4]
    have h := square_interval (ml:ℝ) (mh:ℝ) mu 4 hml hmh
    dsimp only [P4]
    push_cast [Rat.cast_max]
    linarith only [h,hvar]
  have hE0 : 0 ≤ e2 := by
    exact (add_nonneg hV0 (mul_self_nonneg mh)).trans (le_up _)
  have hD0 : 0 ≤ d2 := by
    exact (add_nonneg hV0 ((sq_nonneg (ml-8)).trans (le_max_left _ _))).trans (le_up _)
  have hP0 : 0 ≤ P4 :=
    add_nonneg hV0 ((sq_nonneg (ml-4)).trans (le_max_left _ _))
  let T := sqrtUp (e2*d2)
  have hT := (sqrtRound_sound (e2*d2) (mul_nonneg hE0 hD0)).2
  have hT0 : (0:ℝ) ≤ T := (Real.sqrt_nonneg _).trans hT
  have hprod : (e2:ℝ)*(d2:ℝ) ≤ (T:ℝ)^2 := by
    have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT 2
    rw [Real.sq_sqrt (by exact_mod_cast mul_nonneg hE0 hD0)] at hq
    push_cast at hq
    exact hq
  have habs := clip_abs_product_le d r K hr hr1 Z (fun e => Z e-8)
    (e2:ℝ) (d2:ℝ) (T:ℝ) (by exact_mod_cast hE0)
    (by exact_mod_cast hD0) hT0 hE hD hprod
  have hcross : clipJoint d r K (fun e => Z e*(Z e-8)) ≤ (cross:ℝ) := by
    have he : (fun e => Z e*(Z e-8)) = (fun e =>
        1*(Z e-4)^2+0*(0:ℝ)-16) := by funext e; ring
    rw [he, show (fun e => 1*(Z e-4)^2+0*(0:ℝ)-16) =
      (fun e => 1*(Z e-4)^2+0*(0:ℝ)+(-16)) by funext e; ring,
      clipJoint_linear]
    have hu : (P4:ℝ)-16 ≤ (cross:ℝ) := by
      have hh := cast_le_up (P4-16)
      push_cast at hh
      exact hh
    linarith only [hP,hu]
  have hF : clipJoint d r K (fun e => signedEnvelope (Z e)) ≤ (A2:ℝ) := by
    have he : (fun e => signedEnvelope (Z e)) =
        (fun e => (1/2:ℝ)*(Z e*(Z e-8))+(1/2:ℝ)*|Z e*(Z e-8)|+16) := by
      funext e
      rw [signedEnvelope_eq]
      ring
    rw [he,clipJoint_linear]
    have hu : (16:ℝ)+((cross:ℝ)+(T:ℝ))/2 ≤ (A2:ℝ) := by
      have hh := cast_le_up (16+(cross+T)/2)
      push_cast at hh
      exact hh
    linarith only [hcross,habs,hu]
  have hF0 := clipJoint_nonneg d r K hr hr1 (fun e => signedEnvelope (Z e))
    (fun e => (by norm_num : (0:ℝ) ≤ 16).trans (le_max_left _ _))
  have hA20 : 0 ≤ A2 := by exact_mod_cast hF0.trans hF
  have hAp := (sqrtRound_sound P4 hP0).2
  have hAp0 : (0:ℝ) ≤ Ap := (Real.sqrt_nonneg _).trans hAp
  have hAp2 : (P4:ℝ) ≤ (Ap:ℝ)^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hAp 2
    rwa [Real.sq_sqrt (by exact_mod_cast hP0)] at hh
  have habs4 := clip_abs_product_le d r K hr hr1 (fun e => Z e-4) (fun _ => 1)
    (P4:ℝ) 1 (Ap:ℝ) (by exact_mod_cast hP0) (by norm_num) hAp0 hP
    (by simp [clipJoint_const]) (by simpa only [mul_one] using hAp2)
  simp only [mul_one] at habs4
  have hH : clipJoint d r K (fun e => adverse (Z e)) ≤ (max 0 ((mh-4+Ap)/2):ℚ) := by
    have he : (fun e => adverse (Z e)) =
        (fun e => (1/2:ℝ)*Z e+(1/2:ℝ)*|Z e-4|+(-2)) := by
      funext e
      rw [adverse_eq]
      ring
    rw [he,clipJoint_linear,hmean]
    have hh : ((mh:ℝ)-4+(Ap:ℝ))/2 ≤ (max 0 ((mh-4+Ap)/2):ℚ) := by
      exact_mod_cast le_max_right (0:ℚ) ((mh-4+Ap)/2)
    linarith only [hmh,habs4,hh]
  have hH2 : clipJoint d r K (fun e => adverseSquare (Z e)) ≤ (P4:ℝ) :=
    (clipJoint_mono d r K hr hr1 _ _ (fun e => adverseSquare_le (Z e))).trans hP
  simp only [affineEval_eq]
  change Real.sqrt (clipJoint d r K (fun e => signedEnvelope (Z e))) ≤ (sqrtUp A2:ℝ) ∧
    clipJoint d r K (fun e => adverse (Z e)) ≤ (max 0 ((mh-4+Ap)/2):ℚ) ∧
    Real.sqrt (clipJoint d r K (fun e => adverseSquare (Z e))) ≤ (Ap:ℝ)
  exact ⟨(Real.sqrt_le_sqrt hF).trans (sqrtRound_sound A2 hA20).2,
    hH, (Real.sqrt_le_sqrt hH2).trans hAp⟩

#print axioms clip_abs_product_le
#print axioms roundedPay_sound

end
end Swarm.BBFM7.ClippedDeficitPayment
