import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Finite characteristic-function product with exact one- and two-factor
omission budgets. This is the product-level analytic step in the direct
outer-saddle estimates, not a proof of the remaining local Taylor or
integration bounds.
-/

namespace Swarm.BBFM7.RetainedFourier

structure Factor where
  re : ℝ
  im : ℝ
  gauss : ℝ
  damp : ℝ
  imagCost : ℝ
  realCost : ℝ

def Valid (a : Factor) : Prop :=
  0 ≤ a.damp ∧ a.re^2 + a.im^2 ≤ a.damp^2 ∧
  |a.gauss| ≤ a.damp ∧ |a.im| ≤ a.imagCost ∧
  |a.re-a.gauss| ≤ a.realCost

private theorem abs_of_square {x d : ℝ} (hd : 0 ≤ d)
    (h : x^2 ≤ d^2) : |x| ≤ d := by
  by_contra! hn
  have hp : 0 < (|x|-d)*(|x|+d) :=
    mul_pos (sub_pos.mpr hn) (by linarith [abs_nonneg x])
  nlinarith only [hp, sq_abs x, h]

theorem re_bound {a : Factor} (h : Valid a) : |a.re| ≤ a.damp :=
  abs_of_square h.1 (by linarith [h.2.1, sq_nonneg a.im])

theorem im_bound {a : Factor} (h : Valid a) : |a.im| ≤ a.damp :=
  abs_of_square h.1 (by linarith [h.2.1, sq_nonneg a.re])

theorem imagCost_nonneg {a : Factor} (h : Valid a) : 0 ≤ a.imagCost :=
  (abs_nonneg _).trans h.2.2.2.1

theorem realCost_nonneg {a : Factor} (h : Valid a) : 0 ≤ a.realCost :=
  (abs_nonneg _).trans h.2.2.2.2

def one : Factor := ⟨1, 0, 1, 1, 0, 0⟩

theorem valid_one : Valid one := by
  norm_num [Valid, one]

def combine (a b : Factor) : Factor :=
  ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re,
    a.gauss*b.gauss, a.damp*b.damp,
    a.damp*b.imagCost+a.imagCost*b.damp,
    a.realCost*b.damp+a.damp*b.realCost+a.imagCost*b.imagCost⟩

theorem valid_combine {a b : Factor} (ha : Valid a) (hb : Valid b) :
    Valid (combine a b) := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_, ?_, ?_, ?_⟩
  · change (a.re*b.re-a.im*b.im)^2+(a.re*b.im+a.im*b.re)^2 ≤
      (a.damp*b.damp)^2
    calc
      _ = (a.re^2+a.im^2)*(b.re^2+b.im^2) := by ring
      _ ≤ a.damp^2*b.damp^2 :=
        mul_le_mul ha.2.1 hb.2.1 (by positivity) (by positivity)
      _ = _ := by ring
  · change |a.gauss*b.gauss| ≤ a.damp*b.damp
    rw [abs_mul]
    exact mul_le_mul ha.2.2.1 hb.2.2.1 (abs_nonneg _) ha.1
  · change |a.re*b.im+a.im*b.re| ≤
      a.damp*b.imagCost+a.imagCost*b.damp
    calc
      _ ≤ |a.re*b.im|+|a.im*b.re| := abs_add_le _ _
      _ = |a.re|*|b.im|+|a.im|*|b.re| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul (re_bound ha) hb.2.2.2.1 (abs_nonneg _) ha.1)
        (mul_le_mul ha.2.2.2.1 (re_bound hb) (abs_nonneg _) (imagCost_nonneg ha))
  · change |a.re*b.re-a.im*b.im-a.gauss*b.gauss| ≤
      a.realCost*b.damp+a.damp*b.realCost+a.imagCost*b.imagCost
    calc
      _ = |(a.re-a.gauss)*b.re+a.gauss*(b.re-b.gauss)+ -(a.im*b.im)| := by
        congr 1
        ring
      _ ≤ |(a.re-a.gauss)*b.re+a.gauss*(b.re-b.gauss)|+|-(a.im*b.im)| :=
        abs_add_le _ _
      _ ≤ |(a.re-a.gauss)*b.re|+|a.gauss*(b.re-b.gauss)|+|-(a.im*b.im)| :=
        add_le_add_right (abs_add_le _ _) _
      _ = |a.re-a.gauss|*|b.re|+|a.gauss|*|b.re-b.gauss|+|a.im|*|b.im| := by
        simp only [abs_mul, abs_neg]
      _ ≤ _ := add_le_add (add_le_add
        (mul_le_mul ha.2.2.2.2 (re_bound hb) (abs_nonneg _) (realCost_nonneg ha))
        (mul_le_mul ha.2.2.1 hb.2.2.2.2 (abs_nonneg _) ha.1))
        (mul_le_mul ha.2.2.2.1 hb.2.2.2.1 (abs_nonneg _) (imagCost_nonneg ha))

def fold : List Factor → Factor
  | [] => one
  | a::as => combine a (fold as)

theorem valid_fold (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    Valid (fold l) := by
  induction l with
  | nil => exact valid_one
  | cons a as ih =>
    exact valid_combine (h a (by simp))
      (ih (fun b hb => h b (by simp [hb])))

def toComplex (a : Factor) : ℂ := ⟨a.re,a.im⟩

theorem complex_fold (l : List Factor) :
    toComplex (fold l) = (l.map toComplex).prod := by
  induction l with
  | nil =>
    apply Complex.ext <;> simp [fold, one, toComplex]
  | cons a as ih =>
    simp only [fold, List.map_cons, List.prod_cons, ← ih]
    apply Complex.ext <;> simp [combine, toComplex, Complex.mul_re, Complex.mul_im]

theorem gauss_fold (l : List Factor) :
    (fold l).gauss = (l.map Factor.gauss).prod := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [fold, combine, ih]

/-- Maximum retained damping among all subsets obtained by dropping at
most k factors, including the empty list. No division by a damping factor
is necessary. -/
def retained : ℕ → List Factor → ℝ
  | _, [] => 1
  | 0, a::as => a.damp * retained 0 as
  | k+1, a::as => max (retained k as) (a.damp * retained (k+1) as)

theorem damp_fold (l : List Factor) :
    (fold l).damp = retained 0 l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [fold, combine, retained, ih]

theorem retained_nonneg (l : List Factor) (h : ∀ a ∈ l, Valid a) (k : ℕ) :
    0 ≤ retained k l := by
  induction l generalizing k with
  | nil => simp [retained]
  | cons a as ih =>
    have ht : ∀ b ∈ as, Valid b := fun b hb => h b (by simp [hb])
    cases k with
    | zero =>
      exact mul_nonneg (h a (by simp)).1 (ih ht 0)
    | succ k =>
      exact (ih ht k).trans (le_max_left _ _)

theorem retained_mono (l : List Factor) (h : ∀ a ∈ l, Valid a) (k : ℕ) :
    retained k l ≤ retained (k+1) l := by
  induction l generalizing k with
  | nil => simp [retained]
  | cons a as ih =>
    have ha := (h a (by simp)).1
    have ht : ∀ b ∈ as, Valid b := fun b hb => h b (by simp [hb])
    cases k with
    | zero =>
      change a.damp * retained 0 as ≤ max (retained 0 as) (a.damp*retained 1 as)
      exact (mul_le_mul_of_nonneg_left (ih ht 0) ha).trans (le_max_right _ _)
    | succ k =>
      change max (retained k as) (a.damp*retained (k+1) as) ≤
        max (retained (k+1) as) (a.damp*retained (k+2) as)
      exact max_le_max (ih ht k) (mul_le_mul_of_nonneg_left (ih ht (k+1)) ha)

def sumI (l : List Factor) : ℝ := (l.map Factor.imagCost).sum

def sumE (l : List Factor) : ℝ := (l.map Factor.realCost).sum

def pairI : List Factor → ℝ
  | [] => 0
  | a::as => a.imagCost * sumI as + pairI as

theorem raw_nonneg (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    0 ≤ sumI l ∧ 0 ≤ sumE l ∧ 0 ≤ pairI l := by
  induction l with
  | nil => norm_num [sumI, sumE, pairI]
  | cons a as ih =>
    have ha := h a (by simp)
    obtain ⟨hi, he, hp⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨?_, ?_, ?_⟩
    · simpa [sumI] using add_nonneg (imagCost_nonneg ha) hi
    · simpa [sumE] using add_nonneg (realCost_nonneg ha) he
    · exact add_nonneg (mul_nonneg (imagCost_nonneg ha) hi) hp

/-- The full imaginary error uses only single omissions; the real error
uses one omission for local real errors, two for imaginary pairs. -/
theorem cost_bounds (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    (fold l).imagCost ≤ retained 1 l * sumI l ∧
    (fold l).realCost ≤ retained 1 l * sumE l + retained 2 l * pairI l := by
  induction l with
  | nil => norm_num [fold, one, retained, sumI, sumE, pairI]
  | cons a as ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ as, Valid b := fun b hb => h b (by simp [hb])
    obtain ⟨hi, he⟩ := ih ht
    obtain ⟨si, se, sp⟩ := raw_nonneg as ht
    have ai := imagCost_nonneg ha
    have ae := realCost_nonneg ha
    have d0 : retained 0 as ≤ retained 1 (a::as) := by
      change _ ≤ max _ _
      exact le_max_left _ _
    have d1 : a.damp*retained 1 as ≤ retained 1 (a::as) := by
      change _ ≤ max _ _
      exact le_max_right _ _
    have d2 : a.damp*retained 2 as ≤ retained 2 (a::as) := by
      change _ ≤ max _ _
      exact le_max_right _ _
    have d3 : retained 1 as ≤ retained 2 (a::as) := by
      change _ ≤ max _ _
      exact le_max_left _ _
    constructor
    · change a.damp*(fold as).imagCost+a.imagCost*(fold as).damp ≤
        retained 1 (a::as)*(a.imagCost+sumI as)
      rw [damp_fold]
      calc
        _ ≤ a.damp*(retained 1 as*sumI as)+a.imagCost*retained 0 as :=
          add_le_add_right (mul_le_mul_of_nonneg_left hi ha.1) _
        _ = (a.damp*retained 1 as)*sumI as+retained 0 as*a.imagCost := by ring
        _ ≤ retained 1 (a::as)*sumI as+retained 1 (a::as)*a.imagCost :=
          add_le_add (mul_le_mul_of_nonneg_right d1 si) (mul_le_mul_of_nonneg_right d0 ai)
        _ = _ := by ring
    · change a.realCost*(fold as).damp+a.damp*(fold as).realCost+
        a.imagCost*(fold as).imagCost ≤
        retained 1 (a::as)*(a.realCost+sumE as)+
          retained 2 (a::as)*(a.imagCost*sumI as+pairI as)
      rw [damp_fold]
      calc
        _ ≤ a.realCost*retained 0 as+
            a.damp*(retained 1 as*sumE as+retained 2 as*pairI as)+
            a.imagCost*(retained 1 as*sumI as) :=
          add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left he ha.1) _)
            (mul_le_mul_of_nonneg_left hi ai)
        _ = retained 0 as*a.realCost+(a.damp*retained 1 as)*sumE as+
            ((a.damp*retained 2 as)*pairI as+retained 1 as*(a.imagCost*sumI as)) := by ring
        _ ≤ retained 1 (a::as)*a.realCost+retained 1 (a::as)*sumE as+
            (retained 2 (a::as)*pairI as+retained 2 (a::as)*(a.imagCost*sumI as)) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right d0 ae)
            (mul_le_mul_of_nonneg_right d1 se))
            (add_le_add (mul_le_mul_of_nonneg_right d2 sp)
              (mul_le_mul_of_nonneg_right d3 (mul_nonneg ai si)))
        _ = _ := by ring

theorem pairI_le_square (l : List Factor) (h : ∀ a ∈ l, Valid a) :
    pairI l ≤ (sumI l)^2/2 := by
  induction l with
  | nil => norm_num [pairI, sumI]
  | cons a as ih =>
    have ht : ∀ b ∈ as, Valid b := fun b hb => h b (by simp [hb])
    change a.imagCost*sumI as+pairI as ≤ (a.imagCost+sumI as)^2/2
    nlinarith only [ih ht, sq_nonneg a.imagCost]

/-- Actual finite complex product, compared with the product of real
Gaussian factors after rotation by any phase. The retained damping
has exactly the meaning used by the certificate: at most two omitted
factors, not the full product after division by an uncontrolled modulus. -/
theorem rotated_product_error (l : List Factor) (h : ∀ a ∈ l, Valid a)
    (phase : ℝ) :
    |Real.cos phase * ((l.map toComplex).prod).re -
      Real.sin phase * ((l.map toComplex).prod).im -
      Real.cos phase * (l.map Factor.gauss).prod| ≤
    retained 1 l * sumE l + retained 2 l * pairI l +
      |Real.sin phase| * (retained 1 l * sumI l) := by
  have v := valid_fold l h
  obtain ⟨hi, he⟩ := cost_bounds l h
  rw [← complex_fold, ← gauss_fold]
  change |Real.cos phase*(fold l).re-Real.sin phase*(fold l).im-
      Real.cos phase*(fold l).gauss| ≤ _
  calc
    _ = |Real.cos phase*((fold l).re-(fold l).gauss)+
          -(Real.sin phase*(fold l).im)| := by congr 1 <;> ring
    _ ≤ |Real.cos phase*((fold l).re-(fold l).gauss)|+
          |-(Real.sin phase*(fold l).im)| := abs_add_le _ _
    _ = |Real.cos phase|*|(fold l).re-(fold l).gauss|+
          |Real.sin phase|*|(fold l).im| := by simp only [abs_neg, abs_mul]
    _ ≤ _ := add_le_add
      (by
        have hc : |Real.cos phase| ≤ 1 := abs_le.mpr
          ⟨Real.neg_one_le_cos phase, Real.cos_le_one phase⟩
        calc
          _ ≤ 1*(fold l).realCost :=
            mul_le_mul hc v.2.2.2.2 (abs_nonneg _) zero_le_one
          _ = (fold l).realCost := one_mul _
          _ ≤ _ := he)
      (mul_le_mul_of_nonneg_left (v.2.2.2.1.trans hi) (abs_nonneg _))

#print axioms valid_combine
#print axioms complex_fold
#print axioms cost_bounds
#print axioms rotated_product_error

end Swarm.BBFM7.RetainedFourier
