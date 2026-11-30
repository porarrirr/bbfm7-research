import Swarm.Contributions.BBFM7RetainedFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Swarm.BBFM7.RetainedFourier

noncomputable section

/-- A global fourth-order cosine bound, without a restriction on the
frequency. Derive it from the exact half-angle identity and the cubic
sine remainder. -/
theorem cos_fourth_upper (x : ℝ) :
    Real.cos x ≤ 1-x^2/2+x^4/24 := by
  let y := x/2
  have h1 := Real.abs_sub_sin_le y
  have h2 : |y+Real.sin y| ≤ 2*|y| := by
    calc
      _ ≤ |y|+|Real.sin y| := abs_add_le _ _
      _ ≤ _ := by linarith [Real.abs_sin_le_abs (x := y)]
  have h3 : y^2-(Real.sin y)^2 ≤ y^4/3 := by
    calc
      _ = (y-Real.sin y)*(y+Real.sin y) := by ring
      _ ≤ |(y-Real.sin y)*(y+Real.sin y)| := le_abs_self _
      _ = |y-Real.sin y|*|y+Real.sin y| := abs_mul _ _
      _ ≤ (|y|^3/6)*(2*|y|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (|y|^2)^2/3 := by ring
      _ = _ := by rw [sq_abs]; ring
  have h4 := Real.cos_two_mul y
  have h5 := Real.sin_sq_add_cos_sq y
  have hy : 2*y=x := by dsimp [y]; ring
  rw [hy] at h4
  dsimp [y] at h3 h4 h5
  nlinarith only [h3, h4, h5]

/-- The Gaussian Taylor remainder on the full nonnegative half-line. -/
theorem exp_neg_quadratic (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1-t+t^2/2 := by
  let f : ℝ → ℝ := fun y => 1-y+y^2/2-Real.exp(-y)
  have hd (y : ℝ) : HasDerivAt f (-1+y+Real.exp(-y)) y := by
    have h1 := (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
    have h2 := ((hasDerivAt_id y).pow 2).div_const 2
    have h3 := (hasDerivAt_id y).neg.exp
    convert (h1.add h2).sub h3 using 1 <;> simp [f] <;> ring
  have hm : Monotone f :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
      (fun y => by
        rw [(hd y).deriv]
        linarith [Real.add_one_le_exp (-y)])
  have hh := hm ht
  dsimp [f] at hh
  simp at hh
  linarith

def variance (p : ℝ) : ℝ := p*(1-p)

def bernRe (p t : ℝ) : ℝ :=
  (1-p)*Real.cos (-p*t)+p*Real.cos ((1-p)*t)

def bernIm (p t : ℝ) : ℝ :=
  (1-p)*Real.sin (-p*t)+p*Real.sin ((1-p)*t)

theorem bernoulli_modulus_sq (p t : ℝ) :
    bernRe p t ^ 2 + bernIm p t ^ 2 =
      1-2*variance p*(1-Real.cos t) := by
  have h0 := Real.sin_sq_add_cos_sq (-p*t)
  have h1 := Real.sin_sq_add_cos_sq ((1-p)*t)
  have h2 := Real.cos_sub ((1-p)*t) (-p*t)
  rw [show (1-p)*t-(-p*t)=t by ring] at h2
  unfold bernRe bernIm variance
  linear_combination (1-p)^2*h0+p^2*h1-2*p*(1-p)*h2

theorem bernoulli_damping (p t : ℝ) :
    bernRe p t ^ 2 + bernIm p t ^ 2 ≤
      (Real.exp (-(variance p*(1-Real.cos t))))^2 := by
  rw [bernoulli_modulus_sq]
  have h := Real.add_one_le_exp (-(variance p*(1-Real.cos t))+
    -(variance p*(1-Real.cos t)))
  rw [Real.exp_add] at h
  nlinarith only [h]

theorem gaussian_damping (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |Real.exp (-(variance p*t^2/2))| ≤
      Real.exp (-(variance p*(1-Real.cos t))) := by
  have hv : 0 ≤ variance p := mul_nonneg hp (by linarith)
  have hc : 1-Real.cos t ≤ t^2/2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by
    have hh := mul_le_mul_of_nonneg_left hc hv
    linarith)

theorem bernoulli_imag_cubic (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |bernIm p t| ≤ variance p*(1-2*variance p)*|t|^3/6 := by
  have hq : 0 ≤ 1-p := by linarith
  have h0 : |Real.sin (-p*t)-(-p*t)| ≤ |(-p*t)|^3/6 := by
    rw [abs_sub_comm]
    exact Real.abs_sub_sin_le _
  have h1 : |Real.sin ((1-p)*t)-((1-p)*t)| ≤ |(1-p)*t|^3/6 := by
    rw [abs_sub_comm]
    exact Real.abs_sub_sin_le _
  calc
    _ = |(1-p)*(Real.sin (-p*t)-(-p*t))+
        p*(Real.sin ((1-p)*t)-((1-p)*t))| := by
      unfold bernIm
      congr 1
      ring
    _ ≤ |(1-p)*(Real.sin (-p*t)-(-p*t))|+
        |p*(Real.sin ((1-p)*t)-((1-p)*t))| := abs_add_le _ _
    _ = (1-p)*|Real.sin (-p*t)-(-p*t)|+
        p*|Real.sin ((1-p)*t)-((1-p)*t)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp]
    _ ≤ (1-p)*(|(-p*t)|^3/6)+p*(|(1-p)*t|^3/6) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 hq)
        (mul_le_mul_of_nonneg_left h1 hp)
    _ = _ := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hp, abs_of_nonneg hq]
      unfold variance
      ring

theorem bernoulli_re_interval (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1-variance p*t^2/2 ≤ bernRe p t ∧
    bernRe p t ≤ 1-variance p*t^2/2+
      variance p*(1-3*variance p)*t^4/24 := by
  have hq : 0 ≤ 1-p := by linarith
  have h0 := mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x := -p*t)) hq
  have h1 := mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x := (1-p)*t)) hp
  have h2 := mul_le_mul_of_nonneg_left (cos_fourth_upper (-p*t)) hq
  have h3 := mul_le_mul_of_nonneg_left (cos_fourth_upper ((1-p)*t)) hp
  constructor <;> unfold bernRe variance
  · linarith only [h0, h1]
  · linarith only [h2, h3]

theorem bernoulli_real_fourth (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |bernRe p t-Real.exp (-(variance p*t^2/2))| ≤ variance p*t^4/24 := by
  let v := variance p
  have hv : 0 ≤ v := mul_nonneg hp (by linarith)
  have hv1 : v ≤ 1/4 := by
    dsimp [v, variance]
    nlinarith [sq_nonneg (p-1/2)]
  have ht : 0 ≤ v*t^2/2 := by positivity
  obtain ⟨hlo, hhi⟩ := bernoulli_re_interval p t hp hp1
  change 1-v*t^2/2 ≤ bernRe p t at hlo
  change bernRe p t ≤ 1-v*t^2/2+v*(1-3*v)*t^4/24 at hhi
  have g0 := Real.add_one_le_exp (-(v*t^2/2))
  have g1 := exp_neg_quadratic (v*t^2/2) ht
  have hR : v*(1-3*v)*t^4/24 ≤ v*t^4/24 := by
    have hh := mul_le_mul_of_nonneg_left
      (show 1-3*v ≤ 1 by linarith) (show 0 ≤ v*t^4/24 by positivity)
    linarith only [hh]
  have hG : (v*t^2/2)^2/2 ≤ v*t^4/24 := by
    have hh := mul_le_mul_of_nonneg_right
      (show 3*v ≤ 1 by linarith) (show 0 ≤ v*t^4/24 by positivity)
    linarith only [hh]
  change |bernRe p t-Real.exp (-(v*t^2/2))| ≤ v*t^4/24
  exact abs_le.mpr ⟨by linarith only [hlo,g1,hG], by linarith only [hhi,g0,hR]⟩

/-- The actual centered Bernoulli characteristic function, matched
Gaussian and local Taylor costs used in the saddle proof. Frequency t
already includes the stride. -/
def bernoulli (p t : ℝ) : Factor :=
  ⟨bernRe p t, bernIm p t, Real.exp (-(variance p*t^2/2)),
    Real.exp (-(variance p*(1-Real.cos t))),
    variance p*(1-2*variance p)*|t|^3/6,
    variance p*t^4/24⟩

theorem valid_bernoulli (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Valid (bernoulli p t) :=
  ⟨(Real.exp_pos _).le, bernoulli_damping p t, gaussian_damping p t hp hp1,
    bernoulli_imag_cubic p t hp hp1, bernoulli_real_fourth p t hp hp1⟩

/-- No local moment/Taylor assumptions remain in this finite product
estimate for any list of actual Bernoulli probabilities and strides. -/
theorem bernoulli_product_error (l : List (ℝ × ℝ)) (theta phase : ℝ)
    (hp : ∀ a ∈ l, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    let fs := l.map (fun a => bernoulli a.1 (a.2*theta))
    |Real.cos phase * ((fs.map toComplex).prod).re -
      Real.sin phase * ((fs.map toComplex).prod).im -
      Real.cos phase * (fs.map Factor.gauss).prod| ≤
    retained 1 fs * sumE fs + retained 2 fs * pairI fs +
      |Real.sin phase| * (retained 1 fs * sumI fs) := by
  dsimp only
  apply rotated_product_error
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact valid_bernoulli b.1 (b.2*theta) (hp b hb).1 (hp b hb).2

#print axioms cos_fourth_upper
#print axioms exp_neg_quadratic
#print axioms valid_bernoulli
#print axioms bernoulli_product_error

end

end Swarm.BBFM7.RetainedFourier
