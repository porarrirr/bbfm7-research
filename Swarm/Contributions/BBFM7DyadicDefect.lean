import Swarm.Contributions.BBFM7NonlocalPC
import Mathlib.Algebra.BigOperators.Intervals

open Finset BinaryResearch

namespace Swarm.BBFM7.NonlocalPC

def next (f : ℤ → ℤ) (i : ℤ) : ℤ := f (i+1)

def weighted (s : Finset ℤ) (u f : ℤ → ℤ) : ℤ :=
  ∑ i ∈ s, u i*f i

def moment (s : Finset ℤ) (u f : ℤ → ℤ) : ℤ :=
  weighted s u (fun i => i*diff f i)

def wedge (u v : ℤ → ℤ) (i j : ℤ) : ℤ :=
  v i*u j-u i*v j

def wedgeSum (s : Finset ℤ) (u v a b : ℤ → ℤ) : ℤ :=
  ∑ i ∈ s, ∑ j ∈ s, wedge u v i j*(a i*b j-b i*a j)

def pcDefect (p a b c : ℤ) : ℤ :=
  (p+1)*b^2-b*(a+c)-(p-1)*a*c

lemma pcDefect_nonneg_iff (p a b c : ℤ) :
    0≤pcDefect p a b c ↔ PowerConcaveAt p a b c := by
  unfold pcDefect PowerConcaveAt
  constructor <;> intro h <;> nlinarith only [h]

lemma sum_outer (s : Finset ℤ) (a b : ℤ → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, a i*b j) =
      (∑ i ∈ s, a i)*(∑ j ∈ s, b j) := by
  simp_rw [← mul_sum]
  rw [← sum_mul]

/-- Exterior product pairing reduces to a two-by-two determinant of moments. -/
theorem wedgeSum_eq (s : Finset ℤ) (u v a b : ℤ → ℤ) :
    wedgeSum s u v a b =
      2*(weighted s v a*weighted s u b-weighted s v b*weighted s u a) := by
  unfold wedgeSum weighted
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        ((v i*a i)*(u j*b j)-(v i*b i)*(u j*a j)
        -(u i*a i)*(v j*b j)+(u i*b i)*(v j*a j)) := by
          apply sum_congr rfl
          intro i hi
          apply sum_congr rfl
          intro j hj
          unfold wedge
          ring
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,sum_outer]
      ring

lemma weighted_diff (s : Finset ℤ) (u f : ℤ → ℤ) :
    weighted s u (diff f)=weighted s u (next f)-weighted s u f := by
  unfold weighted diff next
  simp only [mul_sub,sum_sub_distrib]

lemma wedge_swap (u v : ℤ → ℤ) (i j : ℤ) :
    wedge u v j i= -wedge u v i j := by
  unfold wedge
  ring

/-- Exact weighted nonlocal defect formula. This is the algebraic core of
dyadic refinement; no sign, support, or shape premise is used. -/
theorem nonlocal_sum_formula (s : Finset ℤ) (p : ℤ) (u v f : ℤ → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, wedge u v i j*defect p f i j) =
      2*p*(weighted s v (next f)*weighted s u f-
        weighted s v f*weighted s u (next f))-
      2*((weighted s v (next f)-weighted s v f)*moment s u f-
        moment s v f*(weighted s u (next f)-weighted s u f)) := by
  have h : (∑ i ∈ s, ∑ j ∈ s, wedge u v i j*defect p f i j) =
      p*wedgeSum s u v (next f) f-
        wedgeSum s u v (diff f) (fun i => i*diff f i) := by
    unfold wedgeSum
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    unfold defect next
    ring
  rw [h,wedgeSum_eq,wedgeSum_eq,weighted_diff,weighted_diff]
  unfold moment
  ring

/-- Two first-moment identities suffice for exact decomposition of the
refinement PC defect into the binomial wedge-weighted nonlocal defects.
The hypotheses are fulfilled by consecutive entries of the order-p mask. -/
theorem dyadic_defect_from_moments (s : Finset ℤ) (p h : ℤ) (u v f : ℤ → ℤ)
    (hU : 2*moment s u f =
      h*weighted s u (next f)+(p-h)*weighted s u f-p*weighted s v (next f))
    (hV : 2*moment s v f =
      (h-1)*weighted s v (next f)-p*weighted s u f+(p-h+1)*weighted s v f) :
    pcDefect p (weighted s u f+weighted s v f)
      (weighted s u f+weighted s v (next f))
      (weighted s u (next f)+weighted s v (next f)) =
      ∑ i ∈ s, ∑ j ∈ s, wedge u v i j*defect p f i j := by
  rw [nonlocal_sum_formula]
  unfold pcDefect
  linear_combination (weighted s v (next f)-weighted s v f)*hU-
    (weighted s u (next f)-weighted s u f)*hV

/-- A nonnegative binomial wedge on ordered indices and nonlocal PC of the
input imply the refined local PC inequality. The moment premise is the
only kernel-specific part. -/
theorem dyadic_pc_from_moments (s : Finset ℤ) (p h : ℤ) (u v f : ℤ → ℤ)
    (hU : 2*moment s u f =
      h*weighted s u (next f)+(p-h)*weighted s u f-p*weighted s v (next f))
    (hV : 2*moment s v f =
      (h-1)*weighted s v (next f)-p*weighted s u f+(p-h+1)*weighted s v f)
    (hw : ∀ i ∈ s, ∀ j ∈ s, i≤j → 0≤wedge u v i j)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i≤j → 0≤defect p f i j) :
    PowerConcaveAt p (weighted s u f+weighted s v f)
      (weighted s u f+weighted s v (next f))
      (weighted s u (next f)+weighted s v (next f)) := by
  apply (pcDefect_nonneg_iff _ _ _ _).mp
  rw [dyadic_defect_from_moments s p h u v f hU hV]
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  by_cases hij : i≤j
  · exact mul_nonneg (hw i hi j hj hij) (hf i hi j hj hij)
  · rw [wedge_swap u v j i,defect_swap p f j i]
    exact mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (hw j hj i hi (by omega)))
      (neg_nonpos.mpr (hf j hj i hi (by omega)))

end Swarm.BBFM7.NonlocalPC
