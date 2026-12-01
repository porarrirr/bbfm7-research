import Swarm.Contributions.BBFM7RetainedBernoulli
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! One-sided rotated Bernoulli comparison. Unlike the absolute
phase estimate, the first imaginary term is charged only when the
phase has the adverse sign. The entire higher-order complex remainder
uses the same two-omission budget once. -/

namespace Swarm.BBFM7.RetainedFourier.OneSided

noncomputable section

def realZ (x : ℝ) : ℂ := ⟨x, 0⟩
def imagZ (x : ℝ) : ℂ := ⟨0, x⟩

private theorem norm_realZ (x : ℝ) : ‖realZ x‖ = |x| := by
  change ‖(x : ℂ)‖ = |x|
  rw [Complex.norm_real, Real.norm_eq_abs]

private theorem norm_imagZ (x : ℝ) : ‖imagZ x‖ = |x| := by
  have h : imagZ x = realZ x * Complex.I := by
    apply Complex.ext <;> simp [imagZ, realZ, Complex.mul_re, Complex.mul_im]
  rw [h, norm_mul, norm_realZ, Complex.norm_I, mul_one]

private theorem norm_factor {a : Factor} (ha : Valid a) :
    ‖toComplex a‖ ≤ a.damp := by
  have hs : ‖toComplex a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [toComplex, pow_two]
  by_contra! hn
  have hh : 0 < (‖toComplex a‖ - a.damp) * (‖toComplex a‖ + a.damp) :=
    mul_pos (sub_pos.mpr hn) (by linarith [ha.1])
  nlinarith only [hh, hs, ha.2.1]

def realProd : List Factor → ℝ
  | [] => 1
  | a :: l => a.re * realProd l

def firstImag : List Factor → ℝ
  | [] => 0
  | a :: l => a.im * realProd l + a.re * firstImag l

def product (l : List Factor) : ℂ := (l.map toComplex).prod

def gaussProd (l : List Factor) : ℝ := (l.map Factor.gauss).prod

theorem realProd_bound (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    |realProd l| ≤ retained 0 l := by
  induction l with
  | nil => norm_num [realProd, retained]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, Valid b := fun b hb => h b (by simp [hb])
    rw [realProd, retained, abs_mul]
    exact mul_le_mul (re_bound ha) (ih ht) (abs_nonneg _) ha.1

theorem realProd_nonneg (l : List Factor) (h : ∀ a ∈ l, 0 ≤ a.re) :
    0 ≤ realProd l := by
  induction l with
  | nil => norm_num [realProd]
  | cons a l ih =>
    exact mul_nonneg (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem firstImag_nonpos (l : List Factor)
    (h : ∀ a ∈ l, 0 ≤ a.re ∧ a.im ≤ 0) : firstImag l ≤ 0 := by
  induction l with
  | nil => norm_num [firstImag]
  | cons a l ih =>
    have ht : ∀ b ∈ l, 0 ≤ b.re ∧ b.im ≤ 0 := fun b hb => h b (by simp [hb])
    exact add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (h a (by simp)).2
        (realProd_nonneg l (fun b hb => (ht b hb).1)))
      (mul_nonpos_of_nonneg_of_nonpos (h a (by simp)).1 (ih ht))

theorem firstImag_bound (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    |firstImag l| ≤ retained 1 l * sumI l := by
  induction l with
  | nil => norm_num [firstImag, retained, sumI]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, Valid b := fun b hb => h b (by simp [hb])
    have d0 : retained 0 l ≤ retained 1 (a :: l) := by
      change _ ≤ max _ _
      exact le_max_left _ _
    have d1 : a.damp * retained 1 l ≤ retained 1 (a :: l) := by
      change _ ≤ max _ _
      exact le_max_right _ _
    have si := (raw_nonneg l ht).1
    calc
      |firstImag (a :: l)| ≤ |a.im * realProd l| + |a.re * firstImag l| := by
        exact abs_add_le _ _
      _ = |a.im| * |realProd l| + |a.re| * |firstImag l| := by rw [abs_mul, abs_mul]
      _ ≤ a.imagCost * retained 0 l + a.damp * (retained 1 l * sumI l) :=
        add_le_add
          (mul_le_mul ha.2.2.2.1 (realProd_bound l ht) (abs_nonneg _) (imagCost_nonneg ha))
          (mul_le_mul (re_bound ha) (ih ht) (abs_nonneg _) ha.1)
      _ = retained 0 l * a.imagCost + (a.damp * retained 1 l) * sumI l := by ring
      _ ≤ retained 1 (a :: l) * a.imagCost + retained 1 (a :: l) * sumI l :=
        add_le_add (mul_le_mul_of_nonneg_right d0 (imagCost_nonneg ha))
          (mul_le_mul_of_nonneg_right d1 si)
      _ = _ := by simp only [sumI, List.map_cons, List.sum_cons]; ring

theorem real_gauss_error (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    |realProd l - gaussProd l| ≤ retained 1 l * sumE l := by
  induction l with
  | nil => norm_num [realProd, gaussProd, retained, sumE]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, Valid b := fun b hb => h b (by simp [hb])
    have d0 : retained 0 l ≤ retained 1 (a :: l) := by
      change _ ≤ max _ _
      exact le_max_left _ _
    have d1 : a.damp * retained 1 l ≤ retained 1 (a :: l) := by
      change _ ≤ max _ _
      exact le_max_right _ _
    have se := (raw_nonneg l ht).2.1
    have hid : realProd (a :: l) - gaussProd (a :: l) =
        (a.re - a.gauss) * realProd l + a.gauss * (realProd l - gaussProd l) := by
      simp only [realProd, gaussProd, List.map_cons, List.prod_cons]
      ring
    rw [hid]
    calc
      _ ≤ |(a.re - a.gauss) * realProd l| +
          |a.gauss * (realProd l - gaussProd l)| := abs_add_le _ _
      _ = |a.re - a.gauss| * |realProd l| +
          |a.gauss| * |realProd l - gaussProd l| := by rw [abs_mul, abs_mul]
      _ ≤ a.realCost * retained 0 l + a.damp * (retained 1 l * sumE l) :=
        add_le_add
          (mul_le_mul ha.2.2.2.2 (realProd_bound l ht) (abs_nonneg _) (realCost_nonneg ha))
          (mul_le_mul ha.2.2.1 (ih ht) (abs_nonneg _) ha.1)
      _ = retained 0 l * a.realCost + (a.damp * retained 1 l) * sumE l := by ring
      _ ≤ retained 1 (a :: l) * a.realCost + retained 1 (a :: l) * sumE l :=
        add_le_add (mul_le_mul_of_nonneg_right d0 (realCost_nonneg ha))
          (mul_le_mul_of_nonneg_right d1 se)
      _ = _ := by simp only [sumE, List.map_cons, List.sum_cons]; ring

/-- First telescope: remove every imaginary factor, retaining damping. -/
theorem first_difference (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    ‖product l - realZ (realProd l)‖ ≤ retained 1 l * sumI l := by
  induction l with
  | nil =>
      change ‖(1:ℂ) - realZ 1‖ ≤ retained 1 [] * sumI []
      rw [show realZ 1 = (1:ℂ) by rfl, sub_self, norm_zero]
      norm_num [retained, sumI]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, Valid b := fun b hb => h b (by simp [hb])
    have d0 : retained 0 l ≤ retained 1 (a :: l) := by
      change _ ≤ max _ _
      exact le_max_left _ _
    have d1 : a.damp * retained 1 l ≤ retained 1 (a :: l) := by
      change _ ≤ max _ _
      exact le_max_right _ _
    have si := (raw_nonneg l ht).1
    have hid : product (a :: l) - realZ (realProd (a :: l)) =
        toComplex a * (product l - realZ (realProd l)) +
          imagZ a.im * realZ (realProd l) := by
      apply Complex.ext <;>
        simp [product, realProd, realZ, imagZ, toComplex, Complex.mul_re, Complex.mul_im] <;> ring
    rw [hid]
    calc
      _ ≤ ‖toComplex a * (product l - realZ (realProd l))‖ +
          ‖imagZ a.im * realZ (realProd l)‖ := norm_add_le _ _
      _ = ‖toComplex a‖ * ‖product l - realZ (realProd l)‖ +
          |a.im| * |realProd l| := by rw [norm_mul, norm_mul, norm_imagZ, norm_realZ]
      _ ≤ a.damp * (retained 1 l * sumI l) + a.imagCost * retained 0 l :=
        add_le_add
          (mul_le_mul (norm_factor ha) (ih ht) (norm_nonneg _) ha.1)
          (mul_le_mul ha.2.2.2.1 (realProd_bound l ht) (abs_nonneg _) (imagCost_nonneg ha))
      _ = (a.damp * retained 1 l) * sumI l + retained 0 l * a.imagCost := by ring
      _ ≤ retained 1 (a :: l) * sumI l + retained 1 (a :: l) * a.imagCost :=
        add_le_add (mul_le_mul_of_nonneg_right d1 si)
          (mul_le_mul_of_nonneg_right d0 (imagCost_nonneg ha))
      _ = _ := by simp only [sumI, List.map_cons, List.sum_cons]; ring

/-- Preserve the exact signed linear imaginary term. The second
telescope costs one pair of omitted factors, not two separate bounds
on the real and imaginary parts. -/
theorem second_difference (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    ‖product l - (realZ (realProd l) + imagZ (firstImag l))‖ ≤
      retained 2 l * pairI l := by
  induction l with
  | nil =>
      change ‖(1:ℂ) - (realZ 1 + imagZ 0)‖ ≤ retained 2 [] * pairI []
      rw [show realZ 1 = (1:ℂ) by rfl, show imagZ 0 = (0:ℂ) by rfl]
      simp [retained, pairI]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, Valid b := fun b hb => h b (by simp [hb])
    obtain ⟨si, _, sp⟩ := raw_nonneg l ht
    have d1 : retained 1 l ≤ retained 2 (a :: l) := by
      change _ ≤ max _ _
      exact le_max_left _ _
    have d2 : a.damp * retained 2 l ≤ retained 2 (a :: l) := by
      change _ ≤ max _ _
      exact le_max_right _ _
    have hid : product (a :: l) - (realZ (realProd (a :: l)) +
        imagZ (firstImag (a :: l))) =
        realZ a.re * (product l - (realZ (realProd l) + imagZ (firstImag l))) +
          imagZ a.im * (product l - realZ (realProd l)) := by
      apply Complex.ext <;>
        simp [product, realProd, firstImag, realZ, imagZ, toComplex,
          Complex.mul_re, Complex.mul_im] <;> ring
    rw [hid]
    calc
      _ ≤ ‖realZ a.re * (product l - (realZ (realProd l) + imagZ (firstImag l)))‖ +
          ‖imagZ a.im * (product l - realZ (realProd l))‖ := norm_add_le _ _
      _ = |a.re| * ‖product l - (realZ (realProd l) + imagZ (firstImag l))‖ +
          |a.im| * ‖product l - realZ (realProd l)‖ := by
        rw [norm_mul, norm_mul, norm_realZ, norm_imagZ]
      _ ≤ a.damp * (retained 2 l * pairI l) + a.imagCost * (retained 1 l * sumI l) :=
        add_le_add
          (mul_le_mul (re_bound ha) (ih ht) (norm_nonneg _) ha.1)
          (mul_le_mul ha.2.2.2.1 (first_difference l ht) (norm_nonneg _) (imagCost_nonneg ha))
      _ = (a.damp * retained 2 l) * pairI l +
          retained 1 l * (a.imagCost * sumI l) := by ring
      _ ≤ retained 2 (a :: l) * pairI l +
          retained 2 (a :: l) * (a.imagCost * sumI l) :=
        add_le_add (mul_le_mul_of_nonneg_right d2 sp)
          (mul_le_mul_of_nonneg_right d1 (mul_nonneg (imagCost_nonneg ha) si))
      _ = _ := by simp only [pairI]; ring

/-- The useful one-sided phase inequality, valid for arbitrary phase.
Only its negative sine is charged to the first-order imaginary error. -/
theorem rotated_lower (l : List Factor) (h : ∀ a ∈ l, Valid a)
    (hs : ∀ a ∈ l, 0 ≤ a.re ∧ a.im ≤ 0) (phase : ℝ) :
    Real.cos phase * gaussProd l -
      (retained 1 l * sumE l + retained 2 l * pairI l +
        max 0 (-Real.sin phase) * (retained 1 l * sumI l)) ≤
      Real.cos phase * (product l).re - Real.sin phase * (product l).im := by
  let rot : ℂ := ⟨Real.cos phase, Real.sin phase⟩
  have hr : ‖rot‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (Real.cos phase * Real.cos phase +
      Real.sin phase * Real.sin phase) = 1
    rw [show Real.cos phase * Real.cos phase + Real.sin phase * Real.sin phase = 1 by
      nlinarith [Real.sin_sq_add_cos_sq phase], Real.sqrt_one]
  have hrot := Complex.abs_re_le_norm (rot *
    (product l - (realZ (realProd l) + imagZ (firstImag l))))
  rw [norm_mul, hr, one_mul] at hrot
  have hid : (rot * (product l - (realZ (realProd l) + imagZ (firstImag l)))).re =
      Real.cos phase * ((product l).re - realProd l) -
        Real.sin phase * ((product l).im - firstImag l) := by
    simp [rot, realZ, imagZ, Complex.mul_re]
  rw [hid] at hrot
  have hR := abs_le.mp (hrot.trans (second_difference l h))
  have hc : |Real.cos phase| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have he : |Real.cos phase * (realProd l - gaussProd l)| ≤ retained 1 l * sumE l := by
    rw [abs_mul]
    calc
      _ ≤ 1 * (retained 1 l * sumE l) :=
        mul_le_mul hc (real_gauss_error l h) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hL := firstImag_nonpos l hs
  have hI := firstImag_bound l h
  rw [abs_of_nonpos hL] at hI
  have hclip0 : 0 ≤ max 0 (-Real.sin phase) := le_max_left _ _
  have hclip := le_max_right (0 : ℝ) (-Real.sin phase)
  have h1 := mul_le_mul_of_nonneg_right hclip (neg_nonneg.mpr hL)
  have h2 := mul_le_mul_of_nonneg_left hI hclip0
  have hphase : -(max 0 (-Real.sin phase) * (retained 1 l * sumI l)) ≤
      -Real.sin phase * firstImag l := by nlinarith only [h1, h2]
  linarith only [hR.1, (abs_le.mp he).1, hphase]

/-- A phase above the saddle never incurs the first imaginary charge
on the low arc; below the saddle the negative displacement suffices. -/
theorem clipped_phase (delta theta : ℝ) (ht : 0 ≤ theta)
    (hupper : delta * theta ≤ 1) :
    max 0 (-Real.sin (delta * theta)) ≤ theta * max 0 (-delta) := by
  by_cases hd : 0 ≤ delta
  · have hp : 0 ≤ delta * theta := mul_nonneg hd ht
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hp
      (by linarith [Real.two_le_pi] : delta * theta ≤ Real.pi)
    rw [max_eq_left (neg_nonpos.mpr hs), max_eq_left (neg_nonpos.mpr hd), mul_zero]
  · have hd' : delta ≤ 0 := le_of_not_ge hd
    have hp : delta * theta ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd' ht
    have hs := Real.abs_sin_le_abs (x := delta * theta)
    rw [abs_of_nonpos hp] at hs
    rw [max_eq_right (neg_nonneg.mpr hd')]
    apply max_le (mul_nonneg ht (neg_nonneg.mpr hd'))
    have hneg := neg_le_abs (Real.sin (delta * theta))
    linarith only [hs, hneg]

/-- Exact reference variance scaling reduces the lattice Taylor
payment by a factor 64 when lambda <= 1/8. -/
theorem lattice_defect (V N v s : ℝ) (hV : 0 < V) (hN : 0 < N)
    (hv : 0 < v) (hscale : 64 * N * v ≤ V) :
    s ^ 2 - 2 * V * (1 - Real.cos (s / Real.sqrt V)) ≤ s ^ 4 / (768 * N * v) := by
  let t := s / Real.sqrt V
  have ht : V * t ^ 2 = s ^ 2 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt hV.le]
    field_simp [hV.ne']
  have ht4 : V ^ 2 * t ^ 4 = s ^ 4 := by
    calc
      _ = (V * t ^ 2) ^ 2 := by ring
      _ = _ := by rw [ht]; ring
  have hc := cos_fourth_upper t
  have hb := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * V by positivity)
  change s ^ 2 - 2 * V * (1 - Real.cos t) ≤ _
  have hh : s ^ 2 - 2 * V * (1 - Real.cos t) ≤ V * t ^ 4 / 12 := by
    nlinarith only [hb, ht]
  have hq : V * t ^ 4 / 12 = s ^ 4 / (12 * V) := by
    apply (eq_div_iff (show 12 * V ≠ 0 by positivity)).2
    nlinarith only [ht4]
  rw [hq] at hh
  apply hh.trans
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith only [hscale])

end
end Swarm.BBFM7.RetainedFourier.OneSided
