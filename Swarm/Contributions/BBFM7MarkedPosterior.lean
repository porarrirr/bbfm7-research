import BBFM.Binary.PrefixBudget
import Mathlib.Algebra.Polynomial.Derivative

open Polynomial Finset BinaryResearch BinaryShape

namespace Swarm.BBFM7.MarkedPosterior
noncomputable section

/-- An ordinary mask with r unpaired points and l designated pairs
whose two elements must be selected together or not at all. -/
def mask (r l : ℕ) : ℤ[X] :=
  (1 + X)^r * (1 + X^2)^l

def charge (N : ℕ) (P : ℤ[X]) (t : ℕ) : ℤ :=
  ((N : ℤ) - t) * P.coeff t - ((t : ℤ) + 1) * P.coeff (t+1)

lemma one_shape : HasShape (1 : ℤ[X]) 0 := by
  constructor
  · intro k hk
    simp [coeff_one, show k ≠ 0 by omega]
  · intro k hk
    have he : k = 0 := by omega
    subst k
    simp
  · intro k
    simp only [coeff_one]
    split_ifs <;> norm_num
  · intro k hk
    omega

lemma binomial_shape (l : ℕ) : HasShape ((1+X : ℤ[X])^l) l := by
  simpa using binomial_mul_shape (1 : ℤ[X]) 0 l one_shape

lemma mask_shape (r l : ℕ) (hr : 1 ≤ r) :
    HasShape (mask r l) (r+2*l) := by
  have h := binomial_comp_square_shape ((1+X : ℤ[X])^l) l r hr
    (binomial_shape l)
  simp only [pow_comp, add_comp, one_comp, X_comp] at h
  simpa only [mask, Nat.add_comm] using h

lemma mask_nonneg (r l t : ℕ) : 0 ≤ (mask r l).coeff t := by
  unfold mask
  apply coeff_mul_nonneg _ _ (binomial_coeff_nonneg r)
  have h := nonneg_comp_X_pow ((1+X : ℤ[X])^l) 2 (by decide)
    (binomial_coeff_nonneg l)
  simpa only [pow_comp, add_comp, one_comp, X_comp] using h

/-- Euler defect exactly equals a first difference of a mask with one
fewer marked pair. This is a signed identity, not an asymptotic estimate. -/
lemma euler (r l : ℕ) :
    (1+X)*derivative (mask (r+1) (l+1)) -
      C ((r:ℤ)+1+2*((l:ℤ)+1))*mask (r+1) (l+1) =
      C (2*((l:ℤ)+1))*((X-1)*mask (r+1) l) := by
  simp only [mask, derivative_mul, derivative_pow_succ, derivative_add,
    derivative_one, derivative_X, derivative_X_sq, zero_add, mul_one,
    Nat.cast_succ]
  rw [pow_succ (1+X : ℤ[X]) r, pow_succ (1+X^2 : ℤ[X]) l]
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

lemma euler_coeff (r l t : ℕ) :
    charge (r+1+2*(l+1)) (mask (r+1) (l+1)) t =
      2*((l:ℤ)+1)*((mask (r+1) l).coeff t -
        intCoeff (mask (r+1) l) ((t:ℤ)-1)) := by
  have h := congrArg (fun P : ℤ[X] => P.coeff t) (euler r l)
  simp only [add_mul, one_mul, sub_mul, coeff_add, coeff_sub, coeff_C_mul] at h
  unfold charge
  cases t with
  | zero =>
    simp [coeff_derivative, intCoeff] at h ⊢
    linarith only [h]
  | succ t =>
    simp only [Polynomial.coeff_X_mul, coeff_derivative, Nat.cast_succ] at h
    rw [show ((t+1:ℕ):ℤ)-1=(t:ℤ) by omega,intCoeff_nat]
    push_cast
    linarith only [h]

lemma charge_nonneg (r l t : ℕ) (ht : 2*t < r+1+2*l) :
    0 ≤ charge (r+1+2*l) (mask (r+1) l) t := by
  cases l with
  | zero =>
    have h := Nat.choose_succ_right_eq (r+1) t
    have h' : ((r+1).choose (t+1) : ℤ)*((t:ℤ)+1) =
        ((r+1).choose t : ℤ)*((r:ℤ)+1-t) := by
      have h₁ := congrArg (fun x : ℕ => (x:ℤ)) h
      push_cast [Nat.cast_sub (show t ≤ r+1 by omega)] at h₁
      exact h₁
    simp only [mask, pow_zero, mul_one, charge, Nat.mul_zero, Nat.add_zero,
      coeff_one_add_X_pow, Nat.cast_succ]
    linarith only [h']
  | succ l =>
    rw [euler_coeff]
    have h := intCoeff_mono (mask (r+1) l) (r+1+2*l)
      (mask_shape (r+1) l (by omega)) ((t:ℤ)-1) (by omega)
    rw [show (t:ℤ)-1+1=t by ring,intCoeff_nat] at h
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)

lemma mask_le_more_marks (r l t : ℕ) :
    (mask r l).coeff t ≤ (mask r (l+1)).coeff t := by
  have he : mask r (l+1) = mask r l + X^2 * mask r l := by
    simp only [mask, pow_succ]
    ring
  rw [he,coeff_add]
  have h := coeff_mul_nonneg (X^2 : ℤ[X]) (mask r l)
    (by intro k; rw [coeff_X_pow]; split_ifs <;> norm_num)
    (mask_nonneg r l) t
  omega

/-- Refined signed charge: the numerator of the drop in the normalized
coefficient vanishes to first order at the binomial midpoint. It uses
no LC assumption on the source or its lower blocks. -/
theorem charge_upper (r l t : ℕ) (ht : 2*t < r+1+2*(l+1)) :
    (((r+1+2*(l+1):ℕ):ℤ)-t-1) *
        charge (r+1+2*(l+1)) (mask (r+1) (l+1)) t ≤
      2*((l:ℤ)+1)*(((r+1+2*(l+1):ℕ):ℤ)-2*t-1) *
        (mask (r+1) (l+1)).coeff t := by
  let N : ℤ := ((r+1+2*(l+1):ℕ):ℤ)
  let M := mask (r+1) l
  have hinner : (N-t-1)*(M.coeff t-intCoeff M ((t:ℤ)-1)) ≤
      (N-2*t-1)*M.coeff t := by
    cases t with
    | zero => simp [intCoeff]; ring_nf
    | succ t =>
      have h := charge_nonneg r l t (by omega)
      unfold charge at h
      dsimp only [M,N]
      rw [show ((t+1:ℕ):ℤ)-1=(t:ℤ) by omega,intCoeff_nat]
      push_cast at h ⊢
      nlinarith only [h]
  have hsc : 0 ≤ N-2*t-1 := by dsimp [N]; omega
  rw [euler_coeff]
  change (N-t-1)*(2*((l:ℤ)+1)*(M.coeff t-intCoeff M ((t:ℤ)-1))) ≤ _
  calc
    _ = 2*((l:ℤ)+1)*((N-t-1)*(M.coeff t-intCoeff M ((t:ℤ)-1))) := by ring
    _ ≤ 2*((l:ℤ)+1)*((N-2*t-1)*M.coeff t) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ ≤ 2*((l:ℤ)+1)*((N-2*t-1)*(mask (r+1) (l+1)).coeff t) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mask_le_more_marks (r+1) l t) hsc)
        (by positivity)
    _ = _ := by dsimp [N]; ring

/-- The all-paired mask (l=m) is intentionally excluded: it has a real
parity obstruction. All other terms are covered. -/
def mark (m l : ℕ) : ℤ[X] := mask (2*(m-l)) l

theorem mark_charge (m l t : ℕ) (hl : 1 ≤ l) (hlm : l < m) (ht : t < m) :
    0 ≤ charge (2*m) (mark m l) t ∧
    ((2*(m:ℤ))-t-1)*charge (2*m) (mark m l) t ≤
      2*(l:ℤ)*(2*(m:ℤ)-2*t-1)*(mark m l).coeff t := by
  let r := 2*(m-l)-1
  let s := l-1
  have hr : r+1=2*(m-l) := by dsimp [r]; omega
  have hs : s+1=l := by dsimp [s]; omega
  have hN : r+1+2*(s+1)=2*m := by omega
  have h₁ := charge_nonneg r (s+1) t (by omega)
  have h₂ := charge_upper r s t (by omega)
  rw [hN,hr,hs] at h₁ h₂
  push_cast at h₂
  exact ⟨h₁,by simpa only [mark, show (s:ℤ)+1=(l:ℤ) by omega] using h₂⟩

/-- Direct budget for every nonnegative weighted source slice, not just a
single kernel. The remaining lower-coordinate transport is separate. -/
theorem weighted_charge (m t : ℕ) (ht : t < m) (w : ℕ → ℤ)
    (hw : ∀ l ∈ Ico 1 m, 0 ≤ w l) :
    0 ≤ ∑ l ∈ Ico 1 m, w l * charge (2*m) (mark m l) t ∧
    (2*(m:ℤ)-t-1)*(∑ l ∈ Ico 1 m, w l*charge (2*m) (mark m l) t) ≤
      2*(2*(m:ℤ)-2*t-1)*(∑ l ∈ Ico 1 m, (l:ℤ)*w l*(mark m l).coeff t) := by
  constructor
  · apply sum_nonneg
    intro l hl
    have h := mem_Ico.mp hl
    exact mul_nonneg (hw l hl) (mark_charge m l t h.1 h.2 ht).1
  · rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro l hl
    have h := mem_Ico.mp hl
    have hh := mul_le_mul_of_nonneg_left (mark_charge m l t h.1 h.2 ht).2 (hw l hl)
    calc
      _ = w l*((2*(m:ℤ)-t-1)*charge (2*m) (mark m l) t) := by ring
      _ ≤ w l*(2*(l:ℤ)*(2*(m:ℤ)-2*t-1)*(mark m l).coeff t) := hh
      _ = _ := by ring

end
end Swarm.BBFM7.MarkedPosterior

#print axioms Swarm.BBFM7.MarkedPosterior.euler_coeff
#print axioms Swarm.BBFM7.MarkedPosterior.charge_upper
#print axioms Swarm.BBFM7.MarkedPosterior.weighted_charge
