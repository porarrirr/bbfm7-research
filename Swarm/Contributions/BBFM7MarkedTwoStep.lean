import Swarm.Contributions.BBFM7MarkedMoment

open Polynomial Finset BinaryResearch BinaryShape

namespace Swarm.BBFM7.MarkedPosterior
noncomputable section

/-- Two steps preserve parity. Unlike the one-step charge this has
the correct sign even if every pair is marked. -/
def step2Charge (N : ℕ) (P : ℤ[X]) (t : ℕ) : ℤ :=
  ((N:ℤ)-t)*((N:ℤ)-t-1)*P.coeff t -
    ((t:ℤ)+1)*((t:ℤ)+2)*P.coeff (t+2)

lemma step2_eq_adjacent (N : ℕ) (P : ℤ[X]) (t : ℕ) :
    step2Charge N P t =
      ((N:ℤ)-t-1)*charge N P t + ((t:ℤ)+1)*charge N P (t+1) := by
  unfold step2Charge charge
  push_cast
  ring

/-- The midpoint factor in the two-step bound is exact. The proof
uses the smaller mask's Euler inequalities on both sides, not LC. -/
theorem step2_free (r l t : ℕ) (ht : 2*t+2 < r+1+2*(l+1)) :
    0 ≤ step2Charge (r+1+2*(l+1)) (mask (r+1) (l+1)) t ∧
    step2Charge (r+1+2*(l+1)) (mask (r+1) (l+1)) t ≤
      4*((l:ℤ)+1)*(((r+1+2*(l+1):ℕ):ℤ)-2*t-2)*
        (mask (r+1) (l+1)).coeff t := by
  let N : ℕ := r+1+2*(l+1)
  let P := mask (r+1) (l+1)
  let U := mask (r+1) l
  have hn : (N:ℤ) = ((r+1+2*l:ℕ):ℤ)+2 := by dsimp [N]; ring
  have h1 := charge_nonneg r (l+1) t (by omega)
  have h2 := charge_nonneg r (l+1) (t+1) (by omega)
  have hnt : 0 ≤ (N:ℤ)-t-1 := by dsimp [N]; omega
  have htp : 0 ≤ (t:ℤ)+1 := by positivity
  have hd : 0 ≤ (N:ℤ)-2*t-2 := by dsimp [N]; omega
  constructor
  · rw [step2_eq_adjacent]
    exact add_nonneg (mul_nonneg hnt h1) (mul_nonneg htp h2)
  · change step2Charge N P t ≤ 4*((l:ℤ)+1)*((N:ℤ)-2*t-2)*P.coeff t
    have hq := charge_nonneg r l t (by omega)
    have hprev : (t:ℤ)*U.coeff t ≤
        ((N:ℤ)-t-1)*intCoeff U ((t:ℤ)-1) := by
      cases t with
      | zero => simp [intCoeff]
      | succ t =>
        have hh := charge_nonneg r l t (by omega)
        unfold charge at hh
        rw [show ((t+1:ℕ):ℤ)-1=(t:ℤ) by omega,intCoeff_nat]
        rw [hn]
        dsimp [U]
        push_cast at hh ⊢
        linarith only [hh]
    change 0 ≤ (((r+1+2*l:ℕ):ℤ)-t)*U.coeff t -
      ((t:ℤ)+1)*U.coeff (t+1) at hq
    have ha : ((N:ℤ)-t-1)*(U.coeff t-intCoeff U ((t:ℤ)-1)) ≤
        ((N:ℤ)-2*t-1)*U.coeff t := by
      linarith only [hprev]
    have hb : ((t:ℤ)+1)*(U.coeff (t+1)-U.coeff t) ≤
        ((N:ℤ)-2*t-3)*U.coeff t := by
      rw [hn]
      linarith only [hq]
    have e0 : charge N P t = 2*((l:ℤ)+1)*
        (U.coeff t-intCoeff U ((t:ℤ)-1)) := euler_coeff r l t
    have e1 : charge N P (t+1) = 2*((l:ℤ)+1)*
        (U.coeff (t+1)-U.coeff t) := by
      have hh := euler_coeff r l (t+1)
      rw [show ((t+1:ℕ):ℤ)-1=(t:ℤ) by omega,intCoeff_nat] at hh
      exact hh
    calc
      _ = 2*((l:ℤ)+1)*
          (((N:ℤ)-t-1)*(U.coeff t-intCoeff U ((t:ℤ)-1))+
            ((t:ℤ)+1)*(U.coeff (t+1)-U.coeff t)) := by
        rw [step2_eq_adjacent,e0,e1]; ring
      _ ≤ 2*((l:ℤ)+1)*(((N:ℤ)-2*t-1)*U.coeff t+
          ((N:ℤ)-2*t-3)*U.coeff t) :=
        mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
      _ = 4*((l:ℤ)+1)*((N:ℤ)-2*t-2)*U.coeff t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mask_le_more_marks (r+1) l t)
        (mul_nonneg (by positivity) hd)

lemma all_mark_comp (m : ℕ) :
    mask 0 m = ((1+X : ℤ[X])^m).comp (X^2) := by
  simp [mask,pow_comp,add_comp,one_comp,X_comp]

lemma all_mark_even (m j : ℕ) :
    (mask 0 m).coeff (2*j) = (m.choose j:ℤ) := by
  rw [all_mark_comp,comp_square_coeff,ite_eq_left (dvd_mul_right 2 j),
    show 2*j/2=j by omega,coeff_one_add_X_pow]

lemma all_mark_odd (m j : ℕ) :
    (mask 0 m).coeff (2*j+1) = 0 := by
  rw [all_mark_comp,comp_square_coeff,ite_eq_right (by omega : ¬ 2 ∣ 2*j+1)]

/-- The exceptional all-marked mask is no longer an exception for a
two-step comparison. Its exact determinant has a closed formula. -/
theorem step2_all_marked (m t : ℕ) (ht : t<m) :
    step2Charge (2*m) (mask 0 m) t =
      (2*(m:ℤ)-t)*(2*(m:ℤ)-2*t-2)*(mask 0 m).coeff t := by
  rcases Nat.even_or_odd' t with ⟨j,hj|hj⟩
  · rw [hj,step2Charge,show 2*j+2=2*(j+1) by omega,all_mark_even,all_mark_even]
    have h := congrArg (fun z : ℕ => (z:ℤ)) (Nat.choose_succ_right_eq m j)
    push_cast [Nat.cast_sub (show j≤m by omega)] at h
    push_cast
    linear_combination -2*(2*(j:ℤ)+1)*h
  · rw [hj,step2Charge,show 2*j+1+2=2*(j+1)+1 by omega,
      all_mark_odd,all_mark_odd]
    ring

/-- All marks, including the pure even mask, satisfy the same
normalized two-step charge bound. -/
theorem step2_mark (m l t : ℕ) (hl : 1≤l) (hlm : l≤m) (ht : t<m) :
    0 ≤ step2Charge (2*m) (mark m l) t ∧
      step2Charge (2*m) (mark m l) t ≤
        4*(l:ℤ)*(2*(m:ℤ)-2*t-2)*(mark m l).coeff t := by
  by_cases he : l=m
  · subst l
    have heq : mark m m = mask 0 m := by simp [mark]
    rw [heq,step2_all_marked m t ht]
    have hd : 0≤2*(m:ℤ)-2*t-2 := by omega
    have ha : 0≤2*(m:ℤ)-t := by omega
    have hb : 2*(m:ℤ)-t≤4*(m:ℤ) := by omega
    have hp := mask_nonneg 0 m t
    exact ⟨mul_nonneg (mul_nonneg ha hd) hp,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hd) hp⟩
  · by_cases hc : t+1=m
    · have hshape := mask_shape (2*(m-l)) l (by omega)
      have hcoef := hshape.symm (t+2) (by omega)
      rw [show 2*(m-l)+2*l-(t+2)=t by omega] at hcoef
      have hzero : (2*(m:ℤ)-2*t-2)=0 := by omega
      unfold step2Charge mark
      rw [hcoef,hzero]
      push_cast
      have hm : (m:ℤ)=(t:ℤ)+1 := by omega
      rw [hm]
      constructor <;> nlinarith
    · let r := 2*(m-l)-1
      let s := l-1
      have hr : r+1=2*(m-l) := by dsimp [r]; omega
      have hs : s+1=l := by dsimp [s]; omega
      have hN : r+1+2*(s+1)=2*m := by omega
      have h := step2_free r s t (by omega)
      rw [hN,hr,hs] at h
      have hs' : (s:ℤ)+1=(l:ℤ) := by omega
      push_cast at h
      simpa only [mark,hs'] using h

lemma step2_weighted (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L N t : ℕ) :
    step2Charge N (weighted P w L) t =
      ∑ i ∈ range L, w (i+1)*step2Charge N (P (i+1)) t := by
  unfold step2Charge
  rw [weighted_coeff,weighted_coeff,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem step2_mark_moment (m L t : ℕ) (hL : L≤m) (ht : t<m)
    (w : ℕ → ℤ) (hw : ∀ i, 0≤w i) :
    0≤step2Charge (2*m) (weighted (mark m) w L) t ∧
    step2Charge (2*m) (weighted (mark m) w L) t ≤
      4*(2*(m:ℤ)-2*t-2)*(markedMoment (mark m) w L).coeff t := by
  rw [step2_weighted,moment_coeff]
  constructor
  · apply sum_nonneg
    intro i hi
    have hh := step2_mark m (i+1) t (by omega) (by have := mem_range.mp hi; omega) ht
    exact mul_nonneg (hw _) hh.1
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hh := step2_mark m (i+1) t (by omega) (by have := mem_range.mp hi; omega) ht
    calc
      _ ≤ w (i+1)*(4*((i+1:ℕ):ℤ)*(2*(m:ℤ)-2*t-2)*(mark m (i+1)).coeff t) :=
        mul_le_mul_of_nonneg_left hh.2 (hw _)
      _ = _ := by ring

/-- The two-step slope budget implies the original mixed-slope
budget, even when the central value has an alternating perturbation. -/
theorem two_step_suffices (a b c d e f : ℤ) (hd : 0<d) (hf : 0<f)
    (h : e^2*(a*f-c*d)^2 ≤ 2*b^2*d*f*(e^2-d*f)) :
    2*(a*e-d*b)*(f*b-c*e) ≤ b^2*(e^2-d*f) := by
  let x := a*e-d*b
  let y := f*b-c*e
  have hx : f*x+d*y=e*(a*f-c*d) := by dsimp [x,y]; ring
  have hh : 4*d*f*x*y ≤ e^2*(a*f-c*d)^2 := by
    have hs : 0 ≤ (f*x-d*y)^2 := sq_nonneg _
    have hi : e^2*(a*f-c*d)^2-4*d*f*x*y=(f*x-d*y)^2 := by
      calc
        _ = (e*(a*f-c*d))^2-4*d*f*x*y := by ring
        _ = (f*x+d*y)^2-4*d*f*x*y := by rw [hx]
        _ = _ := by ring
    omega
  have hc : 0 < 2*d*f := mul_pos (mul_pos (by norm_num) hd) hf
  apply (mul_le_mul_iff_right₀ hc).mp
  change (2*d*f)*(2*x*y) ≤ (2*d*f)*(b^2*(e^2-d*f))
  calc
    _ = 4*d*f*x*y := by ring
    _ ≤ e^2*(a*f-c*d)^2 := hh
    _ ≤ 2*b^2*d*f*(e^2-d*f) := h
    _ = _ := by ring

end
end Swarm.BBFM7.MarkedPosterior

#print axioms Swarm.BBFM7.MarkedPosterior.step2_mark
#print axioms Swarm.BBFM7.MarkedPosterior.step2_mark_moment
#print axioms Swarm.BBFM7.MarkedPosterior.two_step_suffices
