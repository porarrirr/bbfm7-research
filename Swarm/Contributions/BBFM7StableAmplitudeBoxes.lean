import Swarm.Contributions.BBFM7PhasePrimitives
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact rational small-angle amplitude fields for the #160 / #277
certificate. Use the already kernel-checked literal phase definitions.
The input boxes enclose actual real arguments, not numerical samples. -/

namespace Swarm.BBFM7.StableAmplitude
open Set
open Swarm.BBFM7.PhasePrimitives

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

/-- Monotonicity of the actual variance on the entire nonnegative tilt
domain up to 1, including the endpoint z=1. -/
theorem variance_eq (z : ℝ) (hz : 0 ≤ z) :
    variance z = z/(1+z)^2 := by
  unfold variance probability
  field_simp [show 1+z ≠ 0 by positivity]
  ring

theorem variance_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    variance a ≤ variance b := by
  have hb0 := ha.trans hab
  rw [variance_eq a ha, variance_eq b hb0]
  apply (div_le_div_iff₀ (by positivity : 0 < (1+a)^2)
    (by positivity : 0 < (1+b)^2)).2
  have hprod : a*b ≤ 1 := by
    have h := mul_le_mul (hab.trans hb) hb hb0 (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hprod)]

theorem variance_range (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ variance z ∧ variance z ≤ 1/4 := by
  rw [variance_eq z hz]
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (1+z)^2)).2
  nlinarith only [sq_nonneg (1-z)]

/-- Global positive alias floor, with no trigonometric interval
assumption, even if the cosine box contains -1. -/
theorem alias_floor {z u X : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : u < 1) :
    0 < (1-u)^2/(1+u)^2 ∧
      (1-u)^2/(1+u)^2 ≤ modulusSq z X ∧ modulusSq z X ≤ 1 := by
  have hu0 := hz.trans hzu
  have hv := variance_range z hz
  have hmono := variance_mono hz hzu hu.le
  have he : (1-u)^2/(1+u)^2 = 1-4*variance u := by
    rw [variance_eq u hu0]
    field_simp [show 1+u ≠ 0 by positivity]
    ring
  have hsin : Real.sin (X/2)^2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq (X/2),sq_nonneg (Real.cos (X/2))]
  have hmul := mul_le_mul_of_nonneg_left hsin (show 0 ≤ 4*variance z by linarith [hv.1])
  have hmul0 := mul_nonneg (show 0 ≤ 4*variance z by linarith [hv.1]) (sq_nonneg (Real.sin (X/2)))
  refine ⟨div_pos (pow_pos (sub_pos.mpr hu) _) (by positivity), ?_, ?_⟩
  · rw [he]
    unfold modulusSq
    nlinarith only [hmul,hmono]
  · unfold modulusSq
    linarith

private theorem cos_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1-x^2/2+x^4/24 := by
  have h : 0 ≤ (fun u : ℝ => 1-u^2/2+u^4/24-Real.cos u) x := by
    apply endpoint_nonneg (g := fun u => -u+u^3/6+Real.sin u) hx
    · intro u _
      have h₂ := ((hasDerivAt_id u).pow 2).div_const 2
      have h₄ := ((hasDerivAt_id u).pow 4).div_const 24
      apply (((h₂.const_sub 1).add h₄).sub (Real.hasDerivAt_cos u)).congr_deriv
      simp only [id_eq]
      ring
    · intro u hu
      linarith [Real.sin_ge_sub_cube hu.1]
    · norm_num
  exact sub_nonneg.mp h

theorem sin_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x-x^3/6+x^5/120 := by
  have h : 0 ≤ (fun u : ℝ => u-u^3/6+u^5/120-Real.sin u) x := by
    apply endpoint_nonneg (g := fun u => 1-u^2/2+u^4/24-Real.cos u) hx
    · intro u _
      have h₃ := ((hasDerivAt_id u).pow 3).div_const 6
      have h₅ := ((hasDerivAt_id u).pow 5).div_const 120
      apply ((((hasDerivAt_id u).sub h₃).add h₅).sub (Real.hasDerivAt_sin u)).congr_deriv
      simp only [id_eq]
      ring
    · intro u hu
      exact sub_nonneg.mpr (cos_fourth hu.1)
    · norm_num
  exact sub_nonneg.mp h

private theorem sin_box {a b x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hxb : x ≤ b) (hb : b ≤ 1/2) :
    0 ≤ a-a^3/6 ∧ a-a^3/6 ≤ Real.sin x ∧
      Real.sin x ≤ b-b^3/6+b^5/120 := by
  have hp := Real.pi_gt_three
  have ha' : a ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith⟩
  have hx' : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith⟩
  have hb' : b ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith⟩
  have ha2 : a^2 ≤ (1/2:ℝ)^2 := pow_mono_nn ha (hax.trans (hxb.trans hb)) 2
  refine ⟨?_, (Real.sin_ge_sub_cube ha).trans
    (Real.strictMonoOn_sin.monotoneOn ha' hx' hax), ?_⟩
  · nlinarith only [mul_nonneg ha (show 0 ≤ 1-a^2/6 by linarith)]
  · exact (Real.strictMonoOn_sin.monotoneOn hx' hb' hxb).trans
      (sin_fifth (ha.trans (hax.trans hxb)))

def v {F : Type*} [Field F] (z : F) : F := z/(1+z)^2
def sinLo {F : Type*} [Field F] (x : F) : F := x-x^3/6
def sinHi {F : Type*} [Field F] (x : F) : F := x-x^3/6+x^5/120

noncomputable def loss (z x : ℝ) : ℝ := 4*variance z*Real.sin x^2

theorem loss_bounds {l u a b z x : ℝ}
    (hl : 0 ≤ l) (hlz : l ≤ z) (hzu : z ≤ u) (hu : u ≤ 1)
    (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1/2) :
    4*v l*(sinLo a)^2 ≤ loss z x ∧ loss z x ≤ 4*v u*(sinHi b)^2 := by
  have hz := hl.trans hlz
  have hu0 := hz.trans hzu
  obtain ⟨hs0,hs1,hs2⟩ := sin_box ha hax hxb hb
  have hs := hs0.trans hs1
  have hv1 := variance_mono hl hlz (hzu.trans hu)
  have hv2 := variance_mono hz hzu hu
  unfold loss v sinLo sinHi
  rw [← variance_eq l hl, ← variance_eq u hu0]
  constructor
  · exact mul_le_mul (by linarith only [hv1]) (pow_mono_nn hs0 hs1 2)
      (sq_nonneg _) (by linarith [(variance_range z hz).1])
  · exact mul_le_mul (by linarith only [hv2]) (pow_mono_nn hs hs2 2)
      (sq_nonneg _) (by linarith [(variance_range u hu0).1])

def logPoly {F : Type*} [Field F] (y : F) : F := y+y^2/2+y^3/3+y^4/4
def logLo {F : Type*} [Field F] (y : F) : F := -logPoly y-y^5/(5*(1-y))
def logHi {F : Type*} [Field F] (y : F) : F := -logPoly y-y^5/5

private theorem poly_deriv (u : ℝ) :
    HasDerivAt logPoly (1+u+u^2+u^3) u := by
  unfold logPoly
  have h₂ := ((hasDerivAt_id u).pow 2).div_const 2
  have h₃ := ((hasDerivAt_id u).pow 3).div_const 3
  have h₄ := ((hasDerivAt_id u).pow 4).div_const 4
  apply ((((hasDerivAt_id u).add h₂).add h₃).add h₄).congr_deriv
  simp only [id_eq]
  ring

/-- The remaining series tail after degree four has a rational
two-sided bound. No logarithm value is supplied as a certificate. -/
theorem log_loss_bounds {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) :
    logLo y ≤ Real.log (1-y) ∧ Real.log (1-y) ≤ logHi y := by
  let C : ℝ := 1/(1-y)
  have hC : 0 < 1-y := sub_pos.mpr hy1
  have hd (u : ℝ) (hu : u ∈ Icc 0 y) :
      HasDerivAt (fun x : ℝ => Real.log (1-x)) (-1/(1-u)) u := by
    have hp : 0 < 1-u := by linarith [hu.2]
    have h := (Real.hasDerivAt_log hp.ne').comp u ((hasDerivAt_id u).const_sub 1)
    apply h.congr_deriv
    simp [div_eq_mul_inv]
  have hlo : 0 ≤ (fun u : ℝ => Real.log (1-u)+logPoly u+C*u^5/5) y := by
    apply endpoint_nonneg (g := fun u => u^4*(C-1/(1-u))) hy
    · intro u hu
      have h₅ := (((hasDerivAt_id u).pow 5).const_mul C).div_const 5
      apply (((hd u hu).add (poly_deriv u)).add h₅).congr_deriv
      simp only [id_eq]
      field_simp [show 1-u ≠ 0 by linarith [hu.2]]
      ring
    · intro u hu
      have h : 1/(1-u) ≤ C := by
        dsimp [C]
        exact div_bound (by norm_num : (0:ℝ) ≤ 1) le_rfl hC (by linarith [hu.2])
      exact mul_nonneg (pow_nonneg hu.1 _) (sub_nonneg.mpr h)
    · simp [logPoly]
  have hhi : 0 ≤ (fun u : ℝ => -logPoly u-u^5/5-Real.log (1-u)) y := by
    apply endpoint_nonneg (g := fun u => u^5/(1-u)) hy
    · intro u hu
      have h₅ := ((hasDerivAt_id u).pow 5).div_const 5
      apply ((((poly_deriv u).neg).sub h₅).sub (hd u hu)).congr_deriv
      simp only [id_eq]
      field_simp [show 1-u ≠ 0 by linarith [hu.2]]
      ring
    · intro u hu
      exact div_nonneg (pow_nonneg hu.1 _) (by linarith [hu.2,hy1])
    · simp [logPoly]
  have he : C*y^5/5 = y^5/(5*(1-y)) := by
    dsimp [C]
    field_simp [hC.ne']
  dsimp only at hlo hhi
  rw [he] at hlo
  unfold logLo logHi
  constructor <;> linarith

def sqrtLo {F : Type*} [Field F] (y : F) : F := 1-y/2-y^2/8-y^3/4
def sqrtHi {F : Type*} [Field F] (y : F) : F := 1-y/2-y^2/8

/-- Cubic lower and quadratic upper bounds on sqrt(1-y), using exact
polynomial inequalities rather than a square-root oracle. -/
theorem sqrt_loss_bounds {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1/2) :
    0 ≤ sqrtLo y ∧ sqrtLo y ≤ Real.sqrt (1-y) ∧ Real.sqrt (1-y) ≤ sqrtHi y := by
  have hy2 := pow_mono_nn hy hy1 2
  have hy3 := pow_mono_nn hy hy1 3
  have h0 : 0 ≤ sqrtLo y := by unfold sqrtLo; linarith
  have h1 : 0 ≤ sqrtHi y := by unfold sqrtHi; linarith
  have hlo : (sqrtLo y)^2 ≤ 1-y := by
    have h : 0 ≤ 24-4*y^3-4*y^2-17*y := by linarith
    unfold sqrtLo
    nlinarith only [mul_nonneg (pow_nonneg hy 3) h]
  have hhi : 1-y ≤ (sqrtHi y)^2 := by
    unfold sqrtHi
    nlinarith only [pow_nonneg hy 3,pow_nonneg hy 4]
  have hr := Real.sqrt_nonneg (1-y)
  have hs := Real.sq_sqrt (show 0 ≤ 1-y by linarith)
  refine ⟨h0, ?_, ?_⟩
  · by_contra! h
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < sqrtLo y+Real.sqrt (1-y) by linarith),hs,hlo]
  · by_contra! h
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (1-y)+sqrtHi y by linarith),hs,hhi]

structure Box where
  lo : ℚ
  hi : ℚ
  deriving Repr

def Contains (b : Box) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)
def lossBox (z x : Box) : Box :=
  ⟨4*v z.lo*(sinLo x.lo)^2,4*v z.hi*(sinHi x.hi)^2⟩
def lossCheck (b : Box) : Bool := decide (0 ≤ b.lo ∧ b.hi ≤ 1/2)

theorem lossBox_sound (z x : Box) (Z X : ℝ)
    (hz : Contains z Z) (hx : Contains x X)
    (h : 0 ≤ z.lo ∧ z.hi ≤ 1 ∧ 0 ≤ x.lo ∧ x.hi ≤ 1/2) :
    Contains (lossBox z x) (loss Z X) := by
  have hl : (0:ℝ) ≤ (z.lo:ℝ) := by exact_mod_cast h.1
  have hu : (z.hi:ℝ) ≤ 1 := by exact_mod_cast h.2.1
  have ha : (0:ℝ) ≤ (x.lo:ℝ) := by exact_mod_cast h.2.2.1
  have hb : (x.hi:ℝ) ≤ 1/2 := by
    have h' : (x.hi:ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast h.2.2.2
    norm_num at h'; exact h'
  have hs := loss_bounds hl hz.1 hz.2 hu ha hx.1 hx.2 hb
  simp only [Contains,lossBox,v,sinLo,sinHi] at *
  push_cast
  exact hs

def logBox (y : Box) : Box := ⟨logLo y.hi,logHi y.lo⟩
def sqrtBox (y : Box) : Box := ⟨sqrtLo y.hi,sqrtHi y.lo⟩

theorem logBox_sound (b : Box) (Y : ℝ) (h : Contains b Y)
    (hc : lossCheck b = true) : Contains (logBox b) (Real.log (1-Y)) := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hc
  have hl' : (0:ℝ) ≤ (b.lo:ℝ) := by exact_mod_cast hl
  have hu' : (b.hi:ℝ) ≤ 1/2 := by
    have h' : (b.hi:ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hu
    norm_num at h'; exact h'
  have hhi0 := hl'.trans (h.1.trans h.2)
  have hlo1 : (b.lo:ℝ) < 1 := by linarith [h.1,h.2]
  have hhi1 : (b.hi:ℝ) < 1 := by linarith
  have h₁ := (log_loss_bounds hhi0 hhi1).1.trans
    (Real.log_le_log (show 0 < 1-(b.hi:ℝ) by linarith) (show 1-(b.hi:ℝ) ≤ 1-Y by linarith [h.2]))
  have h₂ := (Real.log_le_log (show 0 < 1-Y by linarith [h.2])
    (show 1-Y ≤ 1-(b.lo:ℝ) by linarith [h.1])).trans
      (log_loss_bounds hl' hlo1).2
  simp only [Contains,logBox,logLo,logHi,logPoly] at *
  push_cast
  exact ⟨h₁,h₂⟩

theorem sqrtBox_sound (b : Box) (Y : ℝ) (h : Contains b Y)
    (hc : lossCheck b = true) :
    0 ≤ ((sqrtBox b).lo:ℝ) ∧ Contains (sqrtBox b) (Real.sqrt (1-Y)) := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hc
  have hl' : (0:ℝ) ≤ (b.lo:ℝ) := by exact_mod_cast hl
  have hu' : (b.hi:ℝ) ≤ 1/2 := by
    have h' : (b.hi:ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hu
    norm_num at h'; exact h'
  have hhi0 := hl'.trans (h.1.trans h.2)
  have hlo1 := h.1.trans (h.2.trans hu')
  have hs₁ := sqrt_loss_bounds hhi0 hu'
  have hs₂ := sqrt_loss_bounds hl' hlo1
  have h₁ := hs₁.2.1.trans (Real.sqrt_le_sqrt (show 1-(b.hi:ℝ) ≤ 1-Y by linarith [h.2]))
  have h₂ := (Real.sqrt_le_sqrt (show 1-Y ≤ 1-(b.lo:ℝ) by linarith [h.1])).trans hs₂.2.2
  simp only [Contains,sqrtBox,sqrtLo,sqrtHi] at *
  push_cast
  exact ⟨hs₁.1,h₁,h₂⟩

def halfAngle (x : Box) : Box := ⟨x.lo/2,x.hi/2⟩
def squaredTilt (z : Box) : Box := ⟨z.lo^2,z.hi^2⟩
def amplitudeCheck (z x : Box) : Bool :=
  (decide (0 ≤ z.lo ∧ z.hi ≤ 1 ∧ 0 ≤ x.lo ∧ x.hi ≤ 1/2) &&
    lossCheck (lossBox z (halfAngle x))) &&
    lossCheck (lossBox (squaredTilt z) x)

def logOne (z x : Box) : Box := logBox (lossBox z (halfAngle x))
def logTwo (z x : Box) : Box :=
  let a := logBox (lossBox (squaredTilt z) x)
  ⟨a.lo/2,a.hi/2⟩

def ratioBox (z x : Box) : Box :=
  let a := lossBox z (halfAngle x)
  let b := sqrtBox (lossBox (squaredTilt z) x)
  ⟨(1-2*v z.hi)*b.lo/(1-a.lo),(1-2*v z.lo)*b.hi/(1-a.hi)⟩

/-- Three literal amplitude fields over the same continuous box.
All guards are rational, and the transition-ratio square root is bounded
by rational polynomials. -/
theorem amplitudeBoxes_sound (z x : Box) (Z X : ℝ)
    (hz : Contains z Z) (hx : Contains x X)
    (hc : amplitudeCheck z x = true) :
    Contains (logOne z x) (Real.log (modulusSq Z X)) ∧
    Contains (logTwo z x) (Real.log (modulusSq (Z^2) (2*X))/2) ∧
    Contains (ratioBox z x) (complexRatio Z X) := by
  unfold amplitudeCheck at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hzl,hzu,hxl,hxu⟩,hcheck1⟩,hcheck2⟩ := hc
  have hzl' : (0:ℝ) ≤ (z.lo:ℝ) := by exact_mod_cast hzl
  have hzu' : (z.hi:ℝ) ≤ 1 := by exact_mod_cast hzu
  have hZ := hzl'.trans hz.1
  have hZ1 := hz.2.trans hzu'
  have hxhalf : Contains (halfAngle x) (X/2) := by
    simp only [Contains,halfAngle]
    push_cast
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hzs : Contains (squaredTilt z) (Z^2) := by
    simp only [Contains,squaredTilt]
    push_cast
    exact ⟨pow_mono_nn hzl' hz.1 2,pow_mono_nn hZ hz.2 2⟩
  have hhalf : 0 ≤ (halfAngle x).lo ∧ (halfAngle x).hi ≤ 1/2 := by
    unfold halfAngle
    constructor <;> dsimp <;> linarith
  have hsq : 0 ≤ (squaredTilt z).lo ∧ (squaredTilt z).hi ≤ 1 := by
    unfold squaredTilt
    constructor
    · exact sq_nonneg _
    · have hu0 : 0 ≤ z.hi := by exact_mod_cast (hZ.trans hz.2)
      nlinarith only [mul_nonneg hu0 (sub_nonneg.mpr hzu),hzu]
  let a := lossBox z (halfAngle x)
  let b := lossBox (squaredTilt z) x
  let Y := loss Z (X/2)
  let W := loss (Z^2) X
  have ha : Contains a Y := lossBox_sound _ _ _ _ hz hxhalf ⟨hzl,hzu,hhalf.1,hhalf.2⟩
  have hb : Contains b W := lossBox_sound _ _ _ _ hzs hx ⟨hsq.1,hsq.2,hxl,hxu⟩
  have hlog1 := logBox_sound a Y ha hcheck1
  have hlog2 := logBox_sound b W hb hcheck2
  have hsqrt := sqrtBox_sound b W hb hcheck2
  have hm1 : modulusSq Z X = 1-Y := rfl
  have hm2 : modulusSq (Z^2) (2*X) = 1-W := by
    unfold modulusSq W loss
    rw [show 2*X/2 = X by ring]
  have hav := of_decide_eq_true hcheck1
  have ah : (a.hi:ℝ) ≤ 1/2 := by
    have h' : (a.hi:ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hav.2
    norm_num at h'; exact h'
  have hvlo := variance_mono hzl' hz.1 hZ1
  have hvhi := variance_mono hZ hz.2 hzu'
  have hu0 := hZ.trans hz.2
  have hr0 : 0 ≤ 1-2*variance (z.hi:ℝ) := by linarith [(variance_range _ hu0).2]
  have hrL : 1-2*variance (z.hi:ℝ) ≤ realRatio Z := by unfold realRatio; linarith
  have hrU : realRatio Z ≤ 1-2*variance (z.lo:ℝ) := by unfold realRatio; linarith
  have hr : 0 ≤ realRatio Z := hr0.trans hrL
  refine ⟨?_,?_,?_⟩
  · rw [hm1]
    exact hlog1
  · rw [hm2]
    simp only [Contains,logTwo]
    push_cast
    exact ⟨by linarith [hlog2.1],by linarith [hlog2.2]⟩
  · rw [show complexRatio Z X = realRatio Z*Real.sqrt (1-W)/(1-Y) by
      unfold complexRatio; rw [hm1,hm2]]
    have hnumL := mul_le_mul hrL hsqrt.2.1 hsqrt.1 hr
    have hnumU := mul_le_mul hrU hsqrt.2.2 (Real.sqrt_nonneg _)
      (hr.trans hrU)
    have hL := div_bound (mul_nonneg hr0 hsqrt.1) hnumL
      (show 0 < 1-Y by linarith [ha.2]) (show 1-Y ≤ 1-(a.lo:ℝ) by linarith [ha.1])
    have hU := div_bound (mul_nonneg hr (Real.sqrt_nonneg _)) hnumU
      (show 0 < 1-(a.hi:ℝ) by linarith) (show 1-(a.hi:ℝ) ≤ 1-Y by linarith [ha.2])
    simp only [Contains,ratioBox]
    change (( (1-2*v z.hi)*(sqrtBox b).lo/(1-a.lo) : ℚ):ℝ) ≤ _ ∧
      _ ≤ (((1-2*v z.lo)*(sqrtBox b).hi/(1-a.hi) : ℚ):ℝ)
    unfold v
    push_cast
    rw [← variance_eq _ hu0,← variance_eq _ hzl']
    exact ⟨hL,hU⟩

def sampleZ : Box := ⟨999/1000,9999/10000⟩
def sampleX : Box := ⟨1/8192,1/1024⟩

theorem sample_checked : amplitudeCheck sampleZ sampleX = true := by
  norm_num [amplitudeCheck, lossCheck, lossBox, halfAngle, squaredTilt, v, sinLo, sinHi, sampleZ, sampleX]
theorem sample_ratio : (ratioBox sampleZ sampleX).hi < 501/1000 := by
  norm_num [ratioBox, lossBox, halfAngle, squaredTilt, sqrtBox, sqrtLo, sqrtHi, v, sinLo, sinHi, sampleZ, sampleX]
theorem sample_log : -1/1000000 < (logOne sampleZ sampleX).lo := by
  norm_num [logOne, logBox, logLo, logHi, logPoly, lossBox, halfAngle, v, sinLo, sinHi, sampleZ, sampleX]

end Swarm.BBFM7.StableAmplitude

#print axioms Swarm.BBFM7.StableAmplitude.amplitudeBoxes_sound
#print axioms Swarm.BBFM7.StableAmplitude.alias_floor
