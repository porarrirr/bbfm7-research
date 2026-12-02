import Swarm.Contributions.BBFM7FinePhase

/-! A cancellation-free rational small-angle branch for #160. The
analytic estimates are from the verified FinePhase module (#217).
The interval tests are exact rational comparisons; no transcendental
value supplied by a certificate is trusted. -/

namespace Swarm.BBFM7.CancellationFree
open Set
open Swarm.BBFM7.FinePhase

private theorem pow_mono_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (n : ℕ) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (ha.trans hab) n)

private theorem div_bound {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) : a/d ≤ b/c := by
  apply (div_le_div_iff₀ (hc.trans_le hcd) hc).2
  exact (mul_le_mul_of_nonneg_right hab hc.le).trans
    (mul_le_mul_of_nonneg_left hcd (ha.trans hab))

private theorem endpoint_nonneg {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ u ∈ Icc 0 x, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ Icc 0 x, 0 ≤ g u) (h0 : 0 ≤ f 0) : 0 ≤ f x := by
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun u hu => (hf u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hf u (interior_subset hu)).deriv]
      exact hg u (interior_subset hu)
  exact h0.trans (hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx)

theorem arctan_bounds {q : ℝ} (hq : 0 ≤ q) :
    q/(1+q^2) ≤ Real.arctan q ∧ Real.arctan q ≤ q := by
  let C : ℝ := 1/(1+q^2)
  have h₁ : 0 ≤ (fun u : ℝ => Real.arctan u-C*u) q := by
    apply endpoint_nonneg (g := fun u => 1/(1+u^2)-C) hq
    · intro u _
      have hd : HasDerivAt (fun y => Real.arctan y - C * y) (1 / (1 + u ^ 2) - C * 1) u :=
        (Real.hasDerivAt_arctan u).sub ((hasDerivAt_id u).const_mul C)
      simpa only [mul_one] using hd
    · intro u hu
      apply sub_nonneg.mpr
      exact div_bound (by norm_num : (0:ℝ) ≤ 1) le_rfl
        (by positivity) (by linarith [pow_mono_nn hu.1 hu.2 2])
    · simp
  have h₂ : 0 ≤ (fun u : ℝ => u-Real.arctan u) q := by
    apply endpoint_nonneg (g := fun u => 1-1/(1+u^2)) hq
    · intro u _
      exact (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
    · intro u _
      exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 1+u^2)).2
        (by nlinarith only [sq_nonneg u]))
    · simp
  constructor
  · have h : C*q ≤ Real.arctan q := sub_nonneg.mp h₁
    convert h using 1
    dsimp [C]
    ring
  · exact sub_nonneg.mp h₂

/-- Bounds that retain the small factor 1-z and the cubic dependence
on x. In contrast, enclosing p*x and phase separately loses this scale. -/
theorem alpha_bounds {l u a b z x : ℝ}
    (hl : 0 ≤ l) (hlz : l ≤ z) (hzu : z ≤ u) (hu : u ≤ 1)
    (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1/2) :
    (l*(1-u)/(1+u)^3)*(a^3*(1/6-b^2/120)) ≤ deficit z x ∧
    deficit z x ≤ (u*(1-l)/(1+l)^3)*b^3/(6*(1-b^2/4)) := by
  have hz := hl.trans hlz
  have hz1 := hzu.trans hu
  have hu0 := hz.trans hzu
  have hx := ha.trans hax
  have hb0 := hx.trans hxb
  have ha2 := pow_mono_nn hx hxb 2
  have hb2 := pow_mono_nn hb0 hb 2
  have hv := variance_bounds hz
  have hsk := skew_bounds hz hz1
  have hNlo : l*(1-u) ≤ z*(1-z) :=
    mul_le_mul hlz (by linarith) (sub_nonneg.mpr hu) hz
  have hNhi : z*(1-z) ≤ u*(1-l) :=
    mul_le_mul hzu (by linarith) (sub_nonneg.mpr hz1) hu0
  have hslo : l*(1-u)/(1+u)^3 ≤ skew z := by
    unfold skew
    exact div_bound (mul_nonneg hl (sub_nonneg.mpr hu)) hNlo
      (by positivity) (pow_mono_nn (by positivity) (by linarith) 3)
  have hshi : skew z ≤ u*(1-l)/(1+l)^3 := by
    unfold skew
    exact div_bound (mul_nonneg hz (sub_nonneg.mpr hz1)) hNhi
      (by positivity) (pow_mono_nn (by positivity) (by linarith) 3)
  have hplo : a^3*(1/6-b^2/120) ≤ x^3/6-x^5/120 := by
    calc
      _ ≤ x^3*(1/6-x^2/120) :=
        mul_le_mul (pow_mono_nn ha hax 3) (by linarith)
          (by linarith) (pow_nonneg hx 3)
      _ = _ := by ring
  have hden : 0 < 6*(1-b^2/4) := by linarith
  have hvx : variance z*x^2 ≤ b^2/4 := by
    have hh := mul_le_mul hv.2 ha2 (sq_nonneg x) (by norm_num : (0:ℝ) ≤ 1/4)
    linarith only [hh]
  obtain ⟨hlo,hhi⟩ := deficit_interval hz hz1 hx (hxb.trans hb)
  constructor
  · exact (mul_le_mul hslo hplo
      (mul_nonneg (pow_nonneg ha 3) (by linarith)) hsk.1).trans hlo
  · apply hhi.trans
    apply div_bound (mul_nonneg hsk.1 (pow_nonneg hx 3)) _ hden (by linarith)
    exact mul_le_mul hshi (pow_mono_nn hx hxb 3) (pow_nonneg hx 3)
      (hsk.1.trans hshi)

/-- Positive, cancellation-free endpoint for the carry argument. -/
def argLo {F : Type*} [Field F] (l u a b : F) : F :=
  2*l*(1-u^2)*a*(1-b^2/6) /
    (1+u^4+2*u^2+2*u*(1+u^2))

def argHi {F : Type*} [Field F] (l u b : F) : F :=
  2*u*(1-l^2)*b /
    (1+l^4+2*l^2*(1-2*b^2)+2*l*(1+l^2)*(1-b^2/2))

theorem carry_bounds {l u a b z x : ℝ}
    (hl : 0 ≤ l) (hlz : l ≤ z) (hzu : z ≤ u) (hu : u ≤ 1)
    (hz1 : z < 1)
    (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1/2) :
    argLo l u a b/(1+(argLo l u a b)^2) ≤ 2*phase z x-phase (z^2) (2*x) ∧
    2*phase z x-phase (z^2) (2*x) ≤ argHi l u b := by
  have hz := hl.trans hlz
  have hu0 := hz.trans hzu
  have hx := ha.trans hax
  have hb0 := hx.trans hxb
  have hx2 := pow_mono_nn hx hxb 2
  have hb2 := pow_mono_nn hb0 hb 2
  have hl2 := pow_mono_nn hl hlz 2
  have hu2 := pow_mono_nn hz hzu 2
  have hl4 := pow_mono_nn hl hlz 4
  have hu4 := pow_mono_nn hz hzu 4
  have hu21 := pow_mono_nn hu0 hu 2
  have hcL : 1-b^2/2 ≤ Real.cos x := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hc2L : 1-2*b^2 ≤ Real.cos (2*x) := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := 2*x),hx2]
  have hsL : a*(1-b^2/6) ≤ Real.sin x := by
    calc
      _ ≤ x*(1-x^2/6) :=
        mul_le_mul hax (by linarith) (by linarith) hx
      _ = x-x^3/6 := by ring
      _ ≤ _ := Real.sin_ge_sub_cube hx
  have hs0 : 0 ≤ Real.sin x :=
    (mul_nonneg ha (by linarith : 0 ≤ 1-b^2/6)).trans hsL
  have hsU : Real.sin x ≤ b := (Real.sin_le hx).trans hxb
  have hzC : 0 ≤ 1-z^2 := by linarith only [hu2,hu21]
  have huC : 0 ≤ 1-u^2 := by linarith only [hu21]
  have hlC : 0 ≤ 1-l^2 := by linarith only [hl2,hu2,hu21]
  have hnL : 2*l*(1-u^2)*a*(1-b^2/6) ≤ 2*z*(1-z^2)*Real.sin x := by
    have h := mul_le_mul (mul_le_mul hlz (by linarith : 1-u^2 ≤ 1-z^2) huC hz)
      hsL (mul_nonneg ha (by linarith : 0 ≤ 1-b^2/6)) (mul_nonneg hz hzC)
    nlinarith only [h]
  have hnU : 2*z*(1-z^2)*Real.sin x ≤ 2*u*(1-l^2)*b := by
    have h := mul_le_mul (mul_le_mul hzu (by linarith : 1-z^2 ≤ 1-l^2) hzC hu0)
      hsU hs0 (mul_nonneg hu0 hlC)
    nlinarith only [h]
  let D : ℝ := 1+z^4+2*z^2*Real.cos (2*x)+2*z*(1+z^2)*Real.cos x
  let DL : ℝ := 1+l^4+2*l^2*(1-2*b^2)+2*l*(1+l^2)*(1-b^2/2)
  let DU : ℝ := 1+u^4+2*u^2+2*u*(1+u^2)
  have hDL : 0 < DL := by
    dsimp [DL]
    have h₁ : 0 ≤ 2*l^2*(1-2*b^2) :=
      mul_nonneg (by positivity) (by linarith)
    have h₂ : 0 ≤ 2*l*(1+l^2)*(1-b^2/2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith [pow_nonneg hl 4]
  have hdL : DL ≤ D := by
    have h₁ := mul_le_mul hl2 hc2L (by linarith : 0 ≤ 1-2*b^2) (sq_nonneg z)
    have h₂ : l*(1+l^2) ≤ z*(1+z^2) :=
      mul_le_mul hlz (by linarith) (by positivity) hz
    have h₃ := mul_le_mul h₂ hcL (by linarith : 0 ≤ 1-b^2/2)
      (show 0 ≤ z*(1+z^2) by positivity)
    dsimp [DL,D]
    nlinarith only [hl4,h₁,h₃]
  have hdU : D ≤ DU := by
    have h₁ := mul_le_mul hu2 (Real.cos_le_one (2*x))
      (show 0 ≤ Real.cos (2*x) by linarith) (sq_nonneg u)
    have h₂ : z*(1+z^2) ≤ u*(1+u^2) :=
      mul_le_mul hzu (by linarith) (by positivity) hu0
    have h₃ := mul_le_mul h₂ (Real.cos_le_one x)
      (show 0 ≤ Real.cos x by linarith) (show 0 ≤ u*(1+u^2) by positivity)
    dsimp [D,DU]
    nlinarith only [hu4,h₁,h₃]
  have hnL0 : 0 ≤ 2*l*(1-u^2)*a*(1-b^2/6) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) huC) ha)
      (by linarith)
  have hn0 : 0 ≤ 2*z*(1-z^2)*Real.sin x :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz) hzC) hs0
  have hqlo : argLo l u a b ≤ 2*z*(1-z^2)*Real.sin x/D := by
    unfold argLo
    exact div_bound hnL0 hnL (hDL.trans_le hdL) hdU
  have hqhi : 2*z*(1-z^2)*Real.sin x/D ≤ argHi l u b := by
    unfold argHi
    exact div_bound hn0 hnU hDL hdL
  have hqlo0 : 0 ≤ argLo l u a b := by
    unfold argLo
    exact div_nonneg hnL0 (le_of_lt (hDL.trans_le (hdL.trans hdU)))
  have hq0 : 0 ≤ 2*z*(1-z^2)*Real.sin x/D :=
    div_nonneg hn0 (hDL.trans_le hdL).le
  rw [phase_increment hz hz1 hx (by linarith : x ≤ 3/2)]
  change _ ≤ Real.arctan (2*z*(1-z^2)*Real.sin x/D) ∧
    Real.arctan (2*z*(1-z^2)*Real.sin x/D) ≤ _
  exact ⟨(arctan_bounds hqlo0).1.trans (Real.arctan_mono hqlo),
    (arctan_bounds hq0).2.trans hqhi⟩

structure Box where
  lo : ℚ
  hi : ℚ
  deriving Repr

def Contains (b : Box) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)

def smallCheck (z x : Box) : Bool :=
  decide (0 ≤ z.lo ∧ z.hi ≤ 1 ∧ 0 ≤ x.lo ∧ x.hi ≤ 1/2)

def alphaBox (z x : Box) : Box :=
  ⟨(z.lo*(1-z.hi)/(1+z.hi)^3)*(x.lo^3*(1/6-x.hi^2/120)),
    (z.hi*(1-z.lo)/(1+z.lo)^3)*x.hi^3/(6*(1-x.hi^2/4))⟩

def carryBox (z x : Box) : Box :=
  let q := argLo z.lo z.hi x.lo x.hi
  ⟨q/(1+q^2),argHi z.lo z.hi x.hi⟩

/-- Both small-angle phase fields, over an arbitrary continuous input box. -/
theorem smallBoxes_sound (z x : Box) (Z X : ℝ)
    (hz : Contains z Z) (hx : Contains x X) (hZ : Z < 1)
    (h : smallCheck z x = true) :
    Contains (alphaBox z x) (deficit Z X) ∧
    Contains (carryBox z x) (2*phase Z X-phase (Z^2) (2*X)) := by
  obtain ⟨hzl,hzu,hxl,hxu⟩ := of_decide_eq_true h
  have hzl' : (0:ℝ) ≤ (z.lo:ℝ) := by exact_mod_cast hzl
  have hzu' : (z.hi:ℝ) ≤ 1 := by exact_mod_cast hzu
  have hxl' : (0:ℝ) ≤ (x.lo:ℝ) := by exact_mod_cast hxl
  have hxu' : (x.hi:ℝ) ≤ 1/2 := by
    have h' : (x.hi:ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hxu
    norm_num at h'; exact h'
  have hα := alpha_bounds hzl' hz.1 hz.2 hzu' hxl' hx.1 hx.2 hxu'
  have hb := carry_bounds hzl' hz.1 hz.2 hzu' hZ hxl' hx.1 hx.2 hxu'
  constructor
  · simp only [Contains,alphaBox]
    push_cast
    exact hα
  · simp only [Contains,carryBox,argLo,argHi]
    push_cast
    simpa only [argLo,argHi] using hb

/-- A cheap directed exponential enclosure for the fine levels.
The endpoints use the global Taylor inequalities, not MPFR. -/
theorem exp_neg_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1-t+t^2/2 := by
  have h : 0 ≤ (fun u : ℝ => 1-u+u^2/2-Real.exp (-u)) t := by
    apply endpoint_nonneg (g := fun u => -1+u+Real.exp (-u)) ht
    · intro u _
      have ha := ((hasDerivAt_id u).const_sub 1).add
        (((hasDerivAt_id u).pow 2).div_const 2)
      have he := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      apply (ha.sub he).congr_deriv
      simp only [id_eq]
      ring
    · intro u _
      linarith [Real.add_one_le_exp (-u)]
    · norm_num
  exact sub_nonneg.mp h

theorem exp_neg_cubic {t : ℝ} (ht : 0 ≤ t) :
    1-t+t^2/2-t^3/6 ≤ Real.exp (-t) := by
  have h : 0 ≤ (fun u : ℝ => Real.exp (-u)-(1-u+u^2/2-u^3/6)) t := by
    apply endpoint_nonneg (g := fun u => -Real.exp (-u)+1-u+u^2/2) ht
    · intro u _
      have ha := (((hasDerivAt_id u).const_sub 1).add
        (((hasDerivAt_id u).pow 2).div_const 2)).sub
        (((hasDerivAt_id u).pow 3).div_const 6)
      have he := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      apply (he.sub ha).congr_deriv
      simp only [id_eq]
      ring
    · intro u hu
      linarith [exp_neg_quadratic hu.1]
    · norm_num
  exact sub_nonneg.mp h

def fineExp (t : Box) : Box :=
  ⟨max 0 (1-t.hi+t.hi^2/2-t.hi^3/6),min 1 (1-t.lo+t.lo^2/2)⟩

theorem fineExp_sound (t : Box) (T : ℝ) (ht : Contains t T) (h : 0 ≤ t.lo) :
    Contains (fineExp t) (Real.exp (-T)) := by
  have hlo : (0:ℝ) ≤ (t.lo:ℝ) := by exact_mod_cast h
  have hhi := hlo.trans (ht.1.trans ht.2)
  have hT := hlo.trans ht.1
  have h₁ := (exp_neg_cubic hhi).trans (Real.exp_le_exp.mpr (by linarith [ht.2] : -(t.hi:ℝ) ≤ -T))
  have h₂ := (Real.exp_le_exp.mpr (by linarith [ht.1] : -T ≤ -(t.lo:ℝ))).trans
    (exp_neg_quadratic hlo)
  have h₃ : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor
  · change ((max 0 (1-t.hi+t.hi^2/2-t.hi^3/6) : ℚ) : ℝ) ≤ Real.exp (-T)
    rcases le_total (0:ℚ) (1-t.hi+t.hi^2/2-t.hi^3/6) with hpos | hneg
    · rw [max_eq_right hpos]
      push_cast
      exact h₁
    · rw [max_eq_left hneg]
      simpa only [Rat.cast_zero] using (Real.exp_pos (-T)).le
  · change Real.exp (-T) ≤ ((min 1 (1-t.lo+t.lo^2/2) : ℚ) : ℝ)
    rcases le_total (1:ℚ) (1-t.lo+t.lo^2/2) with hone | hsmall
    · rw [min_eq_left hone]
      simpa only [Rat.cast_one] using h₃
    · rw [min_eq_right hsmall]
      push_cast
      exact h₂

/-- A complete rational input check for the actual continuous fine tilt
and angle. The caller can reuse these endpoints in the larger evaluator. -/
theorem literal_smallBoxes_sound (t x : Box) (T X : ℝ)
    (ht : Contains t T) (hx : Contains x X) (htp : 0 < t.lo)
    (h : smallCheck (fineExp t) x = true) :
    Contains (alphaBox (fineExp t) x) (deficit (Real.exp (-T)) X) ∧
    Contains (carryBox (fineExp t) x)
      (2*phase (Real.exp (-T)) X-phase (Real.exp (-T)^2) (2*X)) := by
  have hp : (0:ℝ) < (t.lo:ℝ) := by exact_mod_cast htp
  exact smallBoxes_sound _ _ _ _ (fineExp_sound t T ht htp.le) hx
    (Real.exp_lt_one_iff.mpr (by linarith [ht.1])) h

/-- Closed rational examples at actual fine dyadic levels, not real samples. -/
def sampleT : Box := ⟨1/8192,129/1048576⟩
def sampleX : Box := ⟨1/8192,129/131072⟩

theorem sample_checked : smallCheck (fineExp sampleT) sampleX = true := by
  norm_num [smallCheck, fineExp, sampleT, sampleX]

theorem sample_alpha_upper : (alphaBox (fineExp sampleT) sampleX).hi < 1/10000000000000 := by
  norm_num [alphaBox, fineExp, sampleT, sampleX]

theorem sample_carry_upper : (carryBox (fineExp sampleT) sampleX).hi < 1/10000000 := by
  norm_num [carryBox, argLo, argHi, fineExp, sampleT, sampleX]

end Swarm.BBFM7.CancellationFree

#print axioms Swarm.BBFM7.CancellationFree.literal_smallBoxes_sound
