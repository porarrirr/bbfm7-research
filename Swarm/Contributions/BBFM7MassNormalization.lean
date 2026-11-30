import BBFM.Binary.PrefixBudget

open Polynomial Finset BinaryResearch
namespace Swarm.BBFM7.MassNormalization

noncomputable def A (m : ℕ) : ℤ := amplitude (2*m)
noncomputable def M (m : ℕ) : ℤ := (numB (2*m)).eval 1

lemma A_pos (m : ℕ) : 0 < A m := (amplitude_bounds _).1

lemma A_step (m : ℕ) : A (m+1) = (jumpLength m : ℤ) * A m := by
  unfold A
  rw [show 2*(m+1)=2*m+2 by omega, amplitude_even]

lemma jumpLength_odd_cast (h : ℕ) :
    (jumpLength (2*h+1) : ℤ) = 2 * (jumpLength h : ℤ) := by
  have he := congrArg (fun P : ℤ[X] => P.eval 1) (jump_odd_index h)
  simpa [eval_mul, eval_comp, jump_eval_one] using he

/-- Exact mass normalization across dyadic refinement. -/
theorem A_even (h : ℕ) : A (2*h) = 2^(2*h) * A h := by
  induction h with
  | zero => simp [A]
  | succ h ih =>
    have h1 : A (2*h+1) = 2 * A (2*h) := by
      rw [A_step, jumpLength_of_even _ (even_two_mul h)]
      norm_num
    have h2 : A (2*h+2) = 2 * (jumpLength h : ℤ) * A (2*h+1) := by
      rw [show 2*h+2=(2*h+1)+1 by omega, A_step, jumpLength_odd_cast]
    rw [show 2*(h+1)=2*h+2 by omega, h2, h1, ih, A_step, pow_add]
    norm_num
    ring

theorem A_half (m : ℕ) : A m = 2^m * A (m/2) := by
  rcases Nat.even_or_odd' m with ⟨h, hm | hm⟩
  · rw [hm, A_even, show 2*h/2=h by omega]
  · rw [hm, A_step, jumpLength_of_even _ (even_two_mul h), A_even,
      show (2*h+1)/2=h by omega, pow_succ]
    norm_num
    ring

lemma M_step (m : ℕ) :
    M (m+1) = (jumpLength m : ℤ)*M m + 2^(2*(m+1))*M ((m+1)/2) := by
  unfold M
  rw [show 2*(m+1)=2*m+2 by omega, numB_even_recurrence]
  simp [eval_mul, eval_add, eval_pow, eval_comp, jump_eval_one, numB_even_part (m+1)]

lemma exponential_budget (m : ℕ) (hm : 0 < m) :
    (2 : ℤ)^m * 5^(m/2) ≤ 4 * 5^(m-1) := by
  rcases Nat.even_or_odd' m with ⟨h, hh | hh⟩
  · have hp : 0 < h := by omega
    rw [hh, show 2*h/2=h by omega, show 2*h=2*(h-1)+2 by omega,
      show 2*(h-1)+2-1=2*(h-1)+1 by omega,
      show h=(h-1)+1 by omega, pow_add, pow_mul]
    -- Use 20^(h-1) <= 25^(h-1).
    have hpow : (20 : ℤ)^(h-1) ≤ 25^(h-1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    -- Avoid depending on normalization of the previous rewrites.
    simp only [pow_succ] at *
    try norm_num at *
    first
    | simpa [pow_mul, pow_add, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hpow (show (0 : ℤ) ≤ 20 by norm_num)
    | nlinarith
  · subst m
    rw [show (2*h+1)/2=h by omega, show 2*h+1-1=2*h by omega, pow_succ, pow_mul,
      pow_mul]
    have hpow : (20 : ℤ)^h ≤ 25^h :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hz : 0 ≤ (25 : ℤ)^h := by positivity
    norm_num at *
    rw [← mul_pow]
    nlinarith

/-- An exponential upper bound for the exact normalized source mass. -/
theorem M_le (m : ℕ) : M m ≤ A m * 5^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m=0
    · subst m
      norm_num [M, A, amplitude, numB_zero]
    · let t := m-1
      have he : t+1=m := by dsimp [t]; omega
      have h1 := ih t (by dsimp [t]; omega)
      have h2 := ih (m/2) (by omega)
      have hj : 0 ≤ (jumpLength t : ℤ) := by positivity
      have hb := mul_le_mul_of_nonneg_left h1 hj
      have hc := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 : ℤ)^(2*m) by positivity)
      have ha := A_half m
      have hs := A_step t
      rw [he] at hs
      have hr := M_step t
      rw [he] at hr
      have hbudget := exponential_budget m (by omega)
      have hd := mul_le_mul_of_nonneg_left hbudget (A_pos m).le
      rw [show 2*m=m+m by omega, pow_add] at hc
      have hx : (2 : ℤ)^m * 2^m * (A (m/2) * 5^(m/2)) =
          A m * (2^m * 5^(m/2)) := by rw [ha]; ring
      rw [hx] at hc
      have hy : (jumpLength t : ℤ) * (A t * 5^t) = A m * 5^t := by
        rw [hs]; ring
      rw [hy] at hb
      have hp : (5 : ℤ)^m = 5^t * 5 := by rw [← he, pow_succ]
      rw [hp]
      dsimp [t] at *
      nlinarith only [hr, hb, hc, hd]

theorem prefix_mass_le (m j : ℕ) (hj : j ≤ m) :
    (prefixNumerator m j).eval 1 ≤ A m * 5^j := by
  have h := prefix_total_mass_ratio m j hj
  change (prefixNumerator m j).eval 1 * A j = M j * A m at h
  have hb := mul_le_mul_of_nonneg_right (M_le j) (A_pos m).le
  have hh : (prefixNumerator m j).eval 1 * A j ≤ (A m * 5^j)*A j := by
    rw [h]
    convert hb using 1 <;> ring
  exact le_of_mul_le_mul_right hh (A_pos j)

#print axioms A_half
#print axioms M_le
#print axioms prefix_mass_le
end Swarm.BBFM7.MassNormalization
