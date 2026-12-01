import Swarm.Contributions.BBFM7LiteralDyadicPaths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
All-depth two-scale Fourier suppression for the literal finite path sum.
The argument descends to the first angle in (1/4,1/2], then retains
two consecutive groups. The original capacity is tracked by a strict
floor inequality, so no selected-scale existence assumption remains.
Independent of the uncompiled module in #206.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators
open Swarm.BBFM7.LiteralDyadicPaths

namespace Swarm.BBFM7.AllDepthFourierTail

noncomputable section

def evalC (t : ℂ) : ℤ[X] →+* ℂ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℂ) t

private lemma evalC_X (t : ℂ) : evalC t X = t := by
  exact Polynomial.eval₂_X _ _

private lemma evalR_X' (z : ℝ) : evalR z X = z := by
  exact Polynomial.eval₂_X _ _

private lemma factor_bound (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (w : ℕ) :
    ‖1+t^w‖ ≤ 1+z^w := by
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖t^w‖ := norm_add_le _ _
    _ = _ := by rw [norm_one, norm_pow, ht]

private lemma plain (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (d m a w : ℕ) :
    ‖evalC t (paths d m a w)‖ ≤ evalR z (paths d m a w) := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  induction d generalizing m a w with
  | zero => simp [paths]
  | succ d ih =>
    simp only [paths, map_sum, map_mul, map_pow, map_add, map_one,
      evalC_X, evalR_X']
    calc
      _ ≤ ∑ j ∈ range (a+1),
          ‖(1+t^w)^(2*j) * (1+t^(2*w))^(m-j) *
            evalC t (paths d (m/2) (j/2) (2*w))‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        apply mul_le_mul
        · apply mul_le_mul
          · exact pow_le_pow_left₀ (norm_nonneg _) (factor_bound t z ht w) _
          · exact pow_le_pow_left₀ (norm_nonneg _) (factor_bound t z ht (2*w)) _
          · positivity
          · positivity
        · exact ih (m/2) (j/2) (2*w)
        · positivity
        · positivity

private lemma group_bound (t : ℂ) (z G : ℝ) (hz : 0 ≤ z)
    (hG : 0 ≤ G) (m j w : ℕ) (hj : j ≤ m)
    (h1 : ‖1+t^w‖^2 ≤ G*(1+z^w)^2)
    (h2 : ‖1+t^(2*w)‖ ≤ G*(1+z^(2*w))) :
    ‖1+t^w‖^(2*j)*‖1+t^(2*w)‖^(m-j) ≤
      G^m*((1+z^w)^(2*j)*(1+z^(2*w))^(m-j)) := by
  rw [pow_mul ‖1+t^w‖ 2 j]
  calc
    _ ≤ (G*(1+z^w)^2)^j*(G*(1+z^(2*w)))^(m-j) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h1 j)
        (pow_le_pow_left₀ (norm_nonneg _) h2 (m-j))
        (by positivity) (by positivity)
    _ = (G^j*G^(m-j))*(((1+z^w)^2)^j*(1+z^(2*w))^(m-j)) := by
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [← pow_add, Nat.add_sub_of_le hj, ← pow_mul]

/-- A uniform envelope for the suffix is transported through the exact
source recurrence by termwise comparison, with no independence premise. -/
private theorem layer (t : ℂ) (z G H : ℝ) (ht : ‖t‖ = z)
    (hG : 0 ≤ G) (d m a w : ℕ) (ha : a ≤ m)
    (g1 : ‖1+t^w‖^2 ≤ G*(1+z^w)^2)
    (g2 : ‖1+t^(2*w)‖ ≤ G*(1+z^(2*w)))
    (hs : ∀ j ≤ a, ‖evalC t (paths d (m/2) (j/2) (2*w))‖ ≤
      H*evalR z (paths d (m/2) (j/2) (2*w))) :
    ‖evalC t (paths (d+1) m a w)‖ ≤
      (G^m*H)*evalR z (paths (d+1) m a w) := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  simp only [paths, map_sum, map_mul, map_pow, map_add, map_one,
    evalC_X, evalR_X']
  calc
    _ ≤ ∑ j ∈ range (a+1),
        ‖(1+t^w)^(2*j)*(1+t^(2*w))^(m-j)*
          evalC t (paths d (m/2) (j/2) (2*w))‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hja : j ≤ a := by have := mem_range.mp hj; omega
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc
        _ ≤ (G^m*((1+z^w)^(2*j)*(1+z^(2*w))^(m-j))) *
              (H*evalR z (paths d (m/2) (j/2) (2*w))) :=
          mul_le_mul (group_bound t z G hz hG m j w (hja.trans ha) g1 g2)
            (hs j hja) (norm_nonneg _) (by positivity)
        _ = _ := by ring

private lemma lift (t : ℂ) (z H : ℝ) (ht : ‖t‖ = z)
    (d m a w : ℕ) (ha : a ≤ m)
    (hs : ∀ j ≤ a, ‖evalC t (paths d (m/2) (j/2) (2*w))‖ ≤
      H*evalR z (paths d (m/2) (j/2) (2*w))) :
    ‖evalC t (paths (d+1) m a w)‖ ≤ H*evalR z (paths (d+1) m a w) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (factor_bound t z ht w) 2
  have h2 := factor_bound t z ht (2*w)
  simpa only [one_mul, one_pow] using
    layer t z 1 H ht (by norm_num) d m a w ha
      (by simpa using h1) (by simpa using h2) hs

private lemma last_layer (t : ℂ) (z G : ℝ) (ht : ‖t‖ = z) (hG : 0 ≤ G)
    (d m a w : ℕ) (ha : a ≤ m)
    (g1 : ‖1+t^w‖^2 ≤ G*(1+z^w)^2)
    (g2 : ‖1+t^(2*w)‖ ≤ G*(1+z^(2*w))) :
    ‖evalC t (paths (d+1) m a w)‖ ≤ G^m*evalR z (paths (d+1) m a w) := by
  simpa only [mul_one] using
    layer t z G 1 ht hG d m a w ha g1 g2
      (fun j _ => by simpa only [one_mul] using plain t z ht d (m/2) (j/2) (2*w))

private lemma norm_add_one_sq (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) :
    ‖1+t‖^2 = 1+2*t.re+z^2 := by
  have h := Complex.sq_norm t
  rw [ht, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
  nlinarith only [h]

private lemma cos_unit (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (5/12:ℝ)*x^2 ≤ 1-Real.cos x := by
  have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hcub : x^3 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_left hsq hx0]
  have hs := Real.sin_ge_sub_cube (show 0 ≤ x/2 by linarith)
  have hl : (23/48:ℝ)*x ≤ Real.sin (x/2) := by nlinarith only [hs,hcub]
  have hh := pow_le_pow_left₀ (show 0 ≤ (23/48:ℝ)*x by positivity) hl 2
  have hc := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2)=x by ring] at hc
  nlinarith only [hc,hh,sq_nonneg x]

private lemma cos_double (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (5/6:ℝ)*x^2 ≤ 1-Real.cos (2*x) := by
  have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hcub : x^3 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_left hsq hx0]
  have hs := Real.sin_ge_sub_cube hx0
  have hl : (5/6:ℝ)*x ≤ Real.sin x := by nlinarith only [hs,hcub]
  have hh := pow_le_pow_left₀ (show 0 ≤ (5/6:ℝ)*x by positivity) hl 2
  nlinarith only [Real.cos_two_mul_eq_one_sub x,hh,sq_nonneg x]

private lemma variance_lower (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1/4) :
    (6/25:ℝ)*(1+Real.exp (-u))^2 ≤ Real.exp (-u) := by
  let y := Real.exp (-u)
  have hy : 3/4 ≤ y := by dsimp [y]; linarith only [hu1,Real.add_one_le_exp (-u)]
  have hy1 : y ≤ 1 := by
    dsimp [y]
    simpa using Real.exp_le_exp.mpr (show -u ≤ 0 by linarith)
  have hp := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy1)
  change (6/25:ℝ)*(1+y)^2 ≤ y
  nlinarith only [hy,hp]

private lemma factor_sq_decay (u x b : ℝ)
    (hb : b*(1+Real.exp (-u))^2 ≤ 2*Real.exp (-u)*(1-Real.cos x)) :
    ‖1+Complex.exp ⟨-u,x⟩‖^2 ≤ Real.exp (-b)*(1+Real.exp (-u))^2 := by
  have hn := norm_add_one_sq (Complex.exp ⟨-u,x⟩) (Real.exp (-u))
    (Complex.norm_exp _)
  rw [Complex.exp_re] at hn
  change ‖1+Complex.exp ⟨-u,x⟩‖^2 =
    1+2*(Real.exp (-u)*Real.cos x)+(Real.exp (-u))^2 at hn
  calc
    _ ≤ (1-b)*(1+Real.exp (-u))^2 := by nlinarith only [hn,hb]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp (-b)]) (sq_nonneg _)

private lemma real_exp_pow (u : ℝ) (n : ℕ) :
    (Real.exp u)^n = Real.exp ((n:ℝ)*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

private lemma complex_exp_pow (u x : ℝ) (n : ℕ) :
    (Complex.exp ⟨-u,x⟩)^n = Complex.exp ⟨-u*(n:ℝ),x*(n:ℝ)⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    symm
    have hz : (⟨-u*((0:ℕ):ℝ),x*((0:ℕ):ℝ)⟩ : ℂ) = 0 := by
      apply Complex.ext <;> simp
    rw [hz, Complex.exp_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · change -u*(n:ℝ)+(-u) = -u*((n+1:ℕ):ℝ)
      push_cast
      ring
    · change x*(n:ℝ)+x = x*((n+1:ℕ):ℝ)
      push_cast
      ring

def circle (lam theta : ℝ) : ℂ := Complex.exp ⟨-lam,theta⟩
def radius (lam : ℝ) : ℝ := Real.exp (-lam)
def prefactor (M : ℕ) (theta : ℝ) : ℝ :=
  (4/3:ℝ)*Real.exp (-3*(M:ℝ)*theta/20)

private lemma circle_norm (lam theta : ℝ) : ‖circle lam theta‖ = radius lam :=
  Complex.norm_exp _

/-- All actual groups at a selected scale satisfy a common damping
bound, including the doubled-stride alternative. -/
private lemma group_decay (lam theta : ℝ) (w : ℕ) (hl : 0 ≤ lam)
    (hlt : lam ≤ theta/8) (hth : 0 ≤ theta)
    (hx : theta*(w:ℝ) ≤ 1) :
    ‖1+(circle lam theta)^w‖^2 ≤ Real.exp (-(theta*(w:ℝ))^2/5)*(1+(radius lam)^w)^2 ∧
    ‖1+(circle lam theta)^(2*w)‖ ≤ Real.exp (-(theta*(w:ℝ))^2/5)*(1+(radius lam)^(2*w)) := by
  let u := lam*(w:ℝ)
  let x := theta*(w:ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hux : u ≤ x/8 := by
    dsimp [u,x]
    linarith only [mul_le_mul_of_nonneg_right hlt (show 0 ≤ (w:ℝ) by positivity)]
  have hx1 : x ≤ 1 := hx
  have hu1 : u ≤ 1/4 := by linarith only [hux,hx1]
  have hu2 : 2*u ≤ 1/4 := by linarith only [hux,hx1]
  have hp := mul_le_mul (variance_lower u hu0 hu1) (cos_unit x hx0 hx1)
    (by positivity : 0 ≤ (5/12:ℝ)*x^2) (Real.exp_pos _).le
  have hp2 := mul_le_mul (variance_lower (2*u) (by positivity) hu2)
    (cos_double x hx0 hx1) (by positivity : 0 ≤ (5/6:ℝ)*x^2) (Real.exp_pos _).le
  have h1 := factor_sq_decay u x (x^2/5) (by nlinarith only [hp])
  have h2 := factor_sq_decay (2*u) (2*x) (2*x^2/5) (by nlinarith only [hp2])
  have he : Real.exp (-(2*x^2/5)) = (Real.exp (-x^2/5))^2 := by
    rw [real_exp_pow]
    congr 1
    norm_num
    ring
  have h2' : ‖1+Complex.exp ⟨-(2*u),2*x⟩‖ ≤
      Real.exp (-x^2/5)*(1+Real.exp (-(2*u))) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ Real.exp (-(2*x^2/5))*(1+Real.exp (-(2*u)))^2 := h2
      _ = _ := by
        rw [he]
        ring
  have h1c : (circle lam theta)^w = Complex.exp ⟨-u,x⟩ := by
    unfold circle
    rw [complex_exp_pow]
    congr 1
    apply Complex.ext
    · dsimp [u]; ring
    · rfl
  have h1r : (radius lam)^w = Real.exp (-u) := by
    unfold radius
    rw [real_exp_pow]
    congr 1
    dsimp [u]
    ring
  have h2c : (circle lam theta)^(2*w) = Complex.exp ⟨-(2*u),2*x⟩ := by
    rw [show 2*w=w*2 by omega, pow_mul, h1c, complex_exp_pow]
    congr 1
    apply Complex.ext
    · change -u*(2:ℝ)=-(2*u)
      ring
    · change x*(2:ℝ)=2*x
      ring
  -- Use the exact square of the already identified scale; no complex
  -- logarithm or branch of an argument is used.
  have h2r : (radius lam)^(2*w) = Real.exp (-(2*u)) := by
    rw [show 2*w=w*2 by omega, pow_mul, h1r, real_exp_pow]
    congr 1
    norm_num
  constructor
  · rw [h1c,h1r]
    have hxp : -((theta*(w:ℝ))^2/5) = -(theta*(w:ℝ))^2/5 := by ring
    rwa [hxp] at h1
  · rw [h2c,h2r]
    exact h2'

private lemma cap_half (M m w : ℕ)
    (hc : (M:ℝ) < ((m:ℝ)+1)*(w:ℝ)) :
    (M:ℝ) < (((m/2:ℕ):ℝ)+1)*((2*w:ℕ):ℝ) := by
  have hn : (m:ℝ)+1 ≤ 2*((m/2:ℕ):ℝ)+2 := by
    exact_mod_cast (show m+1 ≤ 2*(m/2)+2 by omega)
  have hp := mul_le_mul_of_nonneg_right hn (show 0 ≤ (w:ℝ) by positivity)
  push_cast
  nlinarith only [hc,hp]

/-- The exact floor losses for the two selected scales cost at most
1/4 in the exponent. This is an all-row estimate. -/
theorem two_scale_scalar (M m w : ℕ) (theta : ℝ)
    (hth : 0 < theta) (hc : (M:ℝ) < ((m:ℝ)+1)*(w:ℝ))
    (hlo : 1/4 < theta*(w:ℝ)) (hhi : theta*(w:ℝ) ≤ 1/2) :
    (Real.exp (-(theta*(w:ℝ))^2/5))^m *
      (Real.exp (-(theta*((2*w:ℕ):ℝ))^2/5))^(m/2) ≤ prefactor M theta := by
  let x := theta*(w:ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxlo : 1/4 ≤ x := hlo.le
  have hxhi : x ≤ 1/2 := hhi
  have h1 : (M:ℝ)*theta ≤ ((m:ℝ)+1)*x := by
    dsimp [x]
    nlinarith only [mul_le_mul_of_nonneg_right hc.le hth.le]
  have hc2 := cap_half M m w hc
  have h2 : (M:ℝ)*theta ≤ (((m/2:ℕ):ℝ)+1)*(2*x) := by
    dsimp [x]
    push_cast at hc2
    nlinarith only [mul_le_mul_of_nonneg_right hc2.le hth.le]
  have hp1 := mul_le_mul_of_nonneg_right h1 hx0
  have hp2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2*x by positivity)
  have hm := mul_le_mul_of_nonneg_left hxlo (show 0 ≤ (M:ℝ)*theta by positivity)
  have hs : x^2 ≤ 1/4 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxhi)]
  have hE : -(m:ℝ)*x^2/5-((m/2:ℕ):ℝ)*(2*x)^2/5 ≤
      1/4-3*(M:ℝ)*theta/20 := by nlinarith only [hp1,hp2,hm,hs]
  have hfour : Real.exp (1/4) ≤ (4/3:ℝ) := by
    have h : (3/4:ℝ) ≤ Real.exp (-(1:ℝ)/4) := by
      linarith only [Real.add_one_le_exp (-(1:ℝ)/4)]
    rw [show -(1:ℝ)/4=-(1/4) by ring, Real.exp_neg, ← one_div] at h
    have h' := (le_div_iff₀ (Real.exp_pos (1/4))).mp h
    linarith
  have hx2 : theta*((2*w:ℕ):ℝ)=2*x := by dsimp [x]; push_cast; ring
  rw [hx2]
  change (Real.exp (-x^2/5))^m*(Real.exp (-(2*x)^2/5))^(m/2) ≤ _
  rw [real_exp_pow,real_exp_pow,← Real.exp_add]
  calc
    _ ≤ Real.exp (1/4-3*(M:ℝ)*theta/20) := by
      apply Real.exp_le_exp.mpr
      linarith only [hE]
    _ = Real.exp (1/4)*Real.exp (-3*(M:ℝ)*theta/20) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ prefactor M theta := mul_le_mul_of_nonneg_right hfour (Real.exp_pos _).le

/-- Inductive arbitrary-depth selection. There is no choice of a
dyadic scale in the hypotheses. The induction either descends through
one unrestricted layer or uses the next two actual retained layers. -/
theorem suffix_small_angle (M : ℕ) (lam theta : ℝ)
    (hl : 0 ≤ lam) (hlt : lam ≤ theta/8) (hth : 0 < theta)
    (hlarge : 128 ≤ (M:ℝ)*theta)
    (d m a w : ℕ) (hd : m < 2^d) (ha : a ≤ m)
    (hc : (M:ℝ) < ((m:ℝ)+1)*(w:ℝ)) (hx : theta*(w:ℝ) ≤ 1/2) :
    ‖evalC (circle lam theta) (paths d m a w)‖ ≤
      prefactor M theta * evalR (radius lam) (paths d m a w) := by
  induction d generalizing m a w with
  | zero =>
    have hm : m=0 := by norm_num at hd; omega
    subst m
    have hp := mul_lt_mul_of_pos_right hc hth
    norm_num at hp
    nlinarith only [hp,hx,hlarge]
  | succ d ih =>
    by_cases hs : theta*(w:ℝ) ≤ 1/4
    · have hd' : m/2 < 2^d := by rw [pow_succ] at hd; omega
      have hx' : theta*((2*w:ℕ):ℝ) ≤ 1/2 := by push_cast; linarith only [hs]
      exact lift _ _ _ (circle_norm lam theta) d m a w ha
        (fun j hj => ih (m/2) (j/2) (2*w) hd' (by omega) (cap_half M m w hc) hx')
    · have hsmall : 1/4 < theta*(w:ℝ) := lt_of_not_ge hs
      cases d with
      | zero =>
        have hm : (m:ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by norm_num at hd; omega)
        have hp := mul_lt_mul_of_pos_right hc hth
        have hp' := mul_le_mul_of_nonneg_right hm (show 0 ≤ theta*(w:ℝ) by positivity)
        nlinarith only [hp,hp',hx,hlarge]
      | succ e =>
        let t := circle lam theta
        let z := radius lam
        let G := Real.exp (-(theta*(w:ℝ))^2/5)
        let H := Real.exp (-(theta*((2*w:ℕ):ℝ))^2/5)
        have hg := group_decay lam theta w hl hlt hth.le (by linarith only [hx])
        have hh := group_decay lam theta (2*w) hl hlt hth.le
          (by push_cast; linarith only [hx])
        have h := layer t z G (H^(m/2)) (circle_norm lam theta) (by dsimp [G]; positivity)
          (e+1) m a w ha hg.1 hg.2
          (fun j hj => last_layer t z H (circle_norm lam theta)
            (by dsimp [H]; positivity) e (m/2) (j/2) (2*w) (by omega) hh.1 hh.2)
        exact h.trans (mul_le_mul_of_nonneg_right
          (two_scale_scalar M m w theta hth hc hsmall hx)
          ((norm_nonneg _).trans (plain t z (circle_norm lam theta) (e+2) m a w)))

/-- Actual root family; lo=0,q=0 is the whole numerator, and
lo=1,q=1,2 are the two positive-core families. -/
def family (d m lo q : ℕ) : ℤ[X] :=
  ∑ i ∈ range (m+1-lo),
    (1+X)^(2*(lo+i)-q)*(1+X^2)^(m-(lo+i))*
      paths d (m/2) ((lo+i)/2) 2

theorem family_small_angle (d m lo q : ℕ) (hd : m < 2^(d+1))
    (lam theta : ℝ) (hl : 0 ≤ lam) (hlt : lam ≤ theta/8)
    (hth : 0 < theta) (hhi : theta ≤ 1/4) (hlarge : 128 ≤ (m:ℝ)*theta) :
    ‖evalC (circle lam theta) (family d m lo q)‖ ≤
      prefactor m theta * evalR (radius lam) (family d m lo q) := by
  let t := circle lam theta
  let z := radius lam
  have ht : ‖t‖=z := circle_norm lam theta
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  have hd' : m/2 < 2^d := by rw [pow_succ] at hd; omega
  have hc0 : (m:ℝ) < ((m:ℝ)+1)*((1:ℕ):ℝ) := by norm_num
  have hc := cap_half m m 1 hc0
  have hx : theta*((2:ℕ):ℝ) ≤ 1/2 := by norm_num; linarith
  change ‖evalC t (family d m lo q)‖ ≤ prefactor m theta * evalR z (family d m lo q)
  simp only [family,map_sum,map_mul,map_pow,map_add,map_one,evalC_X,evalR_X']
  calc
    _ ≤ ∑ i ∈ range (m+1-lo),
        ‖(1+t)^(2*(lo+i)-q)*(1+t^2)^(m-(lo+i))*
          evalC t (paths d (m/2) ((lo+i)/2) 2)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hia : lo+i ≤ m := by have := mem_range.mp hi; omega
      have hS := suffix_small_angle m lam theta hl hlt hth hlarge d (m/2)
        ((lo+i)/2) 2 hd' (by omega) (by simpa using hc) hx
      have hf := factor_bound t z ht 1
      simp only [pow_one] at hf
      rw [norm_mul,norm_mul,norm_pow,norm_pow]
      calc
        _ ≤ ((1+z)^(2*(lo+i)-q)*(1+z^2)^(m-(lo+i))) *
              (prefactor m theta*evalR z (paths d (m/2) ((lo+i)/2) 2)) := by
          apply mul_le_mul
          · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hf _)
              (pow_le_pow_left₀ (norm_nonneg _) (factor_bound t z ht 2) _)
              (by positivity) (by positivity)
          · exact hS
          · positivity
          · positivity
        _ = _ := by ring

private lemma family_source (d m : ℕ) : family d m 0 0 = paths (d+1) m m 1 := by
  simp [family,paths]

private lemma family_core (d m : ℕ) : family d m 1 2 = rootCore d m := by
  unfold family rootCore
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i _
  rw [show 2*(1+i)-2=2*i by omega,show 1+i=i+1 by omega]

private lemma family_once (d m : ℕ) : family d m 1 1 = (1+X)*rootCore d m := by
  unfold family rootCore
  simp only [Nat.add_sub_cancel,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show 2*(1+i)-1=2*i+1 by omega,show 1+i=i+1 by omega,pow_succ]
  ring

theorem source_small_angle (d m : ℕ) (hd : m < 2^(d+1)) (lam theta : ℝ)
    (hl : 0 ≤ lam) (hlt : lam ≤ theta/8) (hth : 0 < theta)
    (hhi : theta ≤ 1/4) (hlarge : 128 ≤ (m:ℝ)*theta) :
    ‖evalC (circle lam theta) (numB (2*m))‖ ≤
      prefactor m theta * evalR (radius lam) (numB (2*m)) := by
  have h := family_small_angle d m 0 0 hd lam theta hl hlt hth hhi hlarge
  rwa [family_source, paths_eq_numB (d+1) m hd] at h

theorem core_small_angle (d m : ℕ) (hd : m < 2^(d+1)) (lam theta : ℝ)
    (hl : 0 ≤ lam) (hlt : lam ≤ theta/8) (hth : 0 < theta)
    (hhi : theta ≤ 1/4) (hlarge : 128 ≤ (m:ℝ)*theta) :
    ‖evalC (circle lam theta) (rootCore d m)‖ ≤
      prefactor m theta * evalR (radius lam) (rootCore d m) := by
  have h := family_small_angle d m 1 2 hd lam theta hl hlt hth hhi hlarge
  rwa [family_core] at h

theorem once_core_small_angle (d m : ℕ) (hd : m < 2^(d+1)) (lam theta : ℝ)
    (hl : 0 ≤ lam) (hlt : lam ≤ theta/8) (hth : 0 < theta)
    (hhi : theta ≤ 1/4) (hlarge : 128 ≤ (m:ℝ)*theta) :
    ‖evalC (circle lam theta) ((1+X)*rootCore d m)‖ ≤
      prefactor m theta * evalR (radius lam) ((1+X)*rootCore d m) := by
  have h := family_small_angle d m 1 1 hd lam theta hl hlt hth hhi hlarge
  rwa [family_once] at h

end

#print axioms two_scale_scalar
#print axioms suffix_small_angle
#print axioms source_small_angle
#print axioms core_small_angle
#print axioms once_core_small_angle

end Swarm.BBFM7.AllDepthFourierTail
