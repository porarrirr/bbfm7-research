import Swarm.Contributions.BBFM7RetainedBernoulli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Signed centered Bernoulli cancellation. The characteristic functions,
Gaussian factors and retained damping are identical to the verified
RetainedFourier factors. Only the error costs decrease. -/

namespace Swarm.BBFM7.RetainedFourier.SignedError

noncomputable section

/-- The exact derivative of the centered imaginary part. -/
theorem imag_deriv (p x : ℝ) :
    HasDerivAt (bernIm p)
      (variance p * (Real.cos ((1-p)*x) - Real.cos (p*x))) x := by
  have h0 : HasDerivAt (fun y : ℝ => Real.sin (-p*y))
      (Real.cos (-p*x)*(-p)) x := by
    convert ((hasDerivAt_id x).const_mul (-p)).sin using 1 <;> simp
  have h1 : HasDerivAt (fun y : ℝ => Real.sin ((1-p)*y))
      (Real.cos ((1-p)*x)*(1-p)) x := by
    convert ((hasDerivAt_id x).const_mul (1-p)).sin using 1 <;> simp
  have hh := (h0.const_mul (1-p)).add (h1.const_mul p)
  have he : (1-p)*(Real.cos (-p*x)*(-p)) +
      p*(Real.cos ((1-p)*x)*(1-p)) =
      variance p*(Real.cos ((1-p)*x)-Real.cos (p*x)) := by
    rw [show -p*x = -(p*x) by ring, Real.cos_neg]
    unfold variance
    ring
  rw [he] at hh
  exact hh

/-- Exploit the exact cancellation of the two cosine derivatives rather
than summing their absolute errors. This bound holds at every frequency. -/
theorem cos_gap (p x : ℝ) :
    |Real.cos ((1-p)*x)-Real.cos (p*x)| ≤ |1-2*p| *x^2/2 := by
  have hA : (1-p)*x = x/2+(1-2*p)*x/2 := by ring
  have hB : p*x = x/2-(1-2*p)*x/2 := by ring
  have he : Real.cos ((1-p)*x)-Real.cos (p*x) =
      -2*Real.sin (x/2)*Real.sin ((1-2*p)*x/2) := by
    rw [hA,hB,Real.cos_add,Real.cos_sub]
    ring
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (2*|x/2|)*|(1-2*p)*x/2| := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := x/2)) (by norm_num)
      · exact Real.abs_sin_le_abs (x := (1-2*p)*x/2)
      · exact abs_nonneg _
      · positivity
    _ = |1-2*p| *|x|^2/2 := by
      simp only [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      ring
    _ = _ := by rw [sq_abs]

/-- The signed third moment v|1-2p| replaces the absolute third moment
v(1-2v). The estimate is global, not a small-angle asymptotic. -/
theorem imag_cubic (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |bernIm p t| ≤ variance p*|1-2*p| *|t|^3/6 := by
  let c := variance p*|1-2*p|
  have hv : 0 ≤ variance p := mul_nonneg hp (by linarith)
  have hgap (x : ℝ) :
      |variance p*(Real.cos ((1-p)*x)-Real.cos (p*x))| ≤ c*x^2/2 := by
    rw [abs_mul,abs_of_nonneg hv]
    calc
      _ ≤ variance p*(|1-2*p| *x^2/2) :=
        mul_le_mul_of_nonneg_left (cos_gap p x) hv
      _ = _ := by dsimp [c]; ring
  let f : ℝ → ℝ := fun x => c*x^3/6-bernIm p x
  let g : ℝ → ℝ := fun x => c*x^3/6+bernIm p x
  have hpow (x : ℝ) : HasDerivAt (fun y : ℝ => c*y^3/6) (c*x^2/2) x := by
    have hraw := ((hasDerivAt_id x).pow 3).const_mul (c/6)
    have h : @HasDerivAt ℝ _ ℝ Real.instAddCommGroup Semiring.toModule _ _
        (fun y : ℝ => (c/6)*(id^3) y)
        ((c/6)*(↑3*id x^(3-1)*1)) x := hraw
    convert h using 1
    · funext y
      simp [pow_succ]
      ring
    · simp only [id_eq]
      ring
  have hf (x : ℝ) : HasDerivAt f
      (c*x^2/2-variance p*(Real.cos ((1-p)*x)-Real.cos (p*x))) x :=
    (hpow x).sub (imag_deriv p x)
  have hg (x : ℝ) : HasDerivAt g
      (c*x^2/2+variance p*(Real.cos ((1-p)*x)-Real.cos (p*x))) x :=
    (hpow x).add (imag_deriv p x)
  have hfm : Monotone f := monotone_of_deriv_nonneg
    (fun x => (hf x).differentiableAt) (fun x => by
      rw [(hf x).deriv]
      linarith only [(abs_le.mp (hgap x)).2])
  have hgm : Monotone g := monotone_of_deriv_nonneg
    (fun x => (hg x).differentiableAt) (fun x => by
      rw [(hg x).deriv]
      linarith only [(abs_le.mp (hgap x)).1])
  have hz : bernIm p 0 = 0 := by simp [bernIm]
  change |bernIm p t| ≤ c*|t|^3/6
  by_cases ht : 0 ≤ t
  · have h1 := hfm ht
    have h2 := hgm ht
    change c*0^3/6-bernIm p 0 ≤ c*t^3/6-bernIm p t at h1
    change c*0^3/6+bernIm p 0 ≤ c*t^3/6+bernIm p t at h2
    norm_num [hz] at h1 h2
    rw [abs_of_nonneg ht]
    exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have h1 := hfm ht'
    have h2 := hgm ht'
    change c*t^3/6-bernIm p t ≤ c*0^3/6-bernIm p 0 at h1
    change c*t^3/6+bernIm p t ≤ c*0^3/6+bernIm p 0 at h2
    norm_num [hz] at h1 h2
    rw [abs_of_nonpos ht']
    have he : c*(-t)^3/6 = -(c*t^3/6) := by ring
    rw [he]
    exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

def fourthCost (v : ℝ) : ℝ := max (v*(1-3*v)) (3*v^2)

/-- The real Bernoulli and Gaussian fourth remainders lie on the same
side of 1-v t²/2. Thus their difference costs their maximum, not their sum. -/
theorem real_fourth (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |bernRe p t-Real.exp (-(variance p*t^2/2))| ≤
      fourthCost (variance p)*t^4/24 := by
  let v := variance p
  have hv : 0 ≤ v := mul_nonneg hp (by linarith)
  obtain ⟨hlo,hhi⟩ := bernoulli_re_interval p t hp hp1
  change 1-v*t^2/2 ≤ bernRe p t at hlo
  change bernRe p t ≤ 1-v*t^2/2+v*(1-3*v)*t^4/24 at hhi
  have hg0 := Real.add_one_le_exp (-(v*t^2/2))
  have hvt : 0 ≤ v*t^2/2 := div_nonneg (mul_nonneg hv (sq_nonneg t)) (by norm_num)
  have hg1 := exp_neg_quadratic (v*t^2/2) hvt
  have hR : v*(1-3*v)*t^4/24 ≤ fourthCost v*t^4/24 := by
    unfold fourthCost
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by norm_num)
  have hG : (v*t^2/2)^2/2 ≤ fourthCost v*t^4/24 := by
    calc
      _ = (3*v^2)*t^4/24 := by ring
      _ ≤ _ := by
        unfold fourthCost
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by norm_num)
  change |bernRe p t-Real.exp (-(v*t^2/2))| ≤ fourthCost v*t^4/24
  exact abs_le.mpr ⟨by linarith only [hlo,hg1,hG],by linarith only [hhi,hg0,hR]⟩

def signedBernoulli (p t : ℝ) : Factor :=
  ⟨bernRe p t, bernIm p t, Real.exp (-(variance p*t^2/2)),
    Real.exp (-(variance p*(1-Real.cos t))),
    variance p*|1-2*p| *|t|^3/6, fourthCost (variance p)*t^4/24⟩

theorem valid_signedBernoulli (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Valid (signedBernoulli p t) :=
  ⟨(Real.exp_pos _).le,bernoulli_damping p t,gaussian_damping p t hp hp1,
    imag_cubic p t hp hp1,real_fourth p t hp hp1⟩

theorem signed_retained_eq (l : List (ℝ × ℝ)) (theta : ℝ) (k : ℕ) :
    retained k (l.map (fun a => signedBernoulli a.1 (a.2*theta))) =
      retained k (l.map (fun a => bernoulli a.1 (a.2*theta))) := by
  induction l generalizing k with
  | nil => simp [retained]
  | cons a as ih =>
    cases k with
    | zero =>
      simp only [retained, List.map_cons]
      rw [ih 0]
      rfl
    | succ k =>
      simp only [retained, List.map_cons]
      rw [ih k, ih (k+1)]
      rfl

/-- The verified characteristic product telescope with the improved costs.
All source-specific damping bounds for the original factors still apply. -/
theorem signed_product_error (l : List (ℝ × ℝ)) (theta phase : ℝ)
    (hp : ∀ a ∈ l, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    let fs := l.map (fun a => signedBernoulli a.1 (a.2*theta))
    |Real.cos phase*((fs.map toComplex).prod).re -
      Real.sin phase*((fs.map toComplex).prod).im -
      Real.cos phase*(fs.map Factor.gauss).prod| ≤
    retained 1 fs*sumE fs + retained 2 fs*pairI fs +
      |Real.sin phase| *(retained 1 fs*sumI fs) := by
  dsimp only
  apply rotated_product_error
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact valid_signedBernoulli b.1 (b.2*theta) (hp b hb).1 (hp b hb).2

end
end Swarm.BBFM7.RetainedFourier.SignedError
