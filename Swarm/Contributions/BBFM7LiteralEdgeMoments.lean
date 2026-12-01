import BBFM.Binary.Results
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Finset

namespace Swarm.BBFM7.LiteralEdgeMoments

def C (n r : ℕ) : ℚ := n.choose r

lemma C_nonneg (n r : ℕ) : 0 ≤ C n r := by
  unfold C
  positivity

lemma C_mono (a b r : ℕ) (h : a ≤ b) : C a r ≤ C b r := by
  unfold C
  exact_mod_cast Nat.choose_le_choose r h

lemma C_pos (n r : ℕ) (h : r ≤ n) : 0 < C n r := by
  unfold C
  exact_mod_cast Nat.choose_pos h

lemma C_zero (n r : ℕ) (h : n < r) : C n r = 0 := by
  simp [C, Nat.choose_eq_zero_of_lt h]

lemma C_step (n r : ℕ) (h : r ≤ n) :
    C n (r+1) * ((r : ℚ)+1) = C n r * ((n : ℚ)-r) := by
  have hh := Nat.choose_succ_right_eq n r
  have hh' : ((n.choose (r+1) * (r+1) : ℕ) : ℚ) =
      ((n.choose r * (n-r) : ℕ) : ℚ) := by exact_mod_cast hh
  push_cast [Nat.cast_sub h] at hh'
  exact hh'

lemma C_pascal (n r : ℕ) : C (n+1) (r+1) = C n r + C n (r+1) := by
  unfold C
  exact_mod_cast Nat.choose_succ_succ' n r

/-- Uniform shift cross-product, including the zero binomial tails. -/
theorem choose_shift_cross (a b h r : ℕ) (hab : a ≤ b) :
    C a r * C (b+h) r ≤ C (a+h) r * C b r := by
  induction r with
  | zero => simp [C]
  | succ r ih =>
    by_cases ha : r+1 ≤ a
    · have har : r ≤ a := by omega
      have hbr : r ≤ b := by omega
      have hah : r ≤ a+h := by omega
      have hbh : r ≤ b+h := by omega
      have hA := C_step a r har
      have hB := C_step (b+h) r hbh
      have hD := C_step (a+h) r hah
      have hE := C_step b r hbr
      have hgap : 0 ≤ (b : ℚ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
      have hh : 0 ≤ (h : ℚ) := by positivity
      have hfac : ((a : ℚ)-r)*(((b+h : ℕ) : ℚ)-r) ≤
          (((a+h : ℕ) : ℚ)-r)*((b : ℚ)-r) := by
        push_cast
        nlinarith only [mul_nonneg hgap hh]
      have hfa : 0 ≤ ((a : ℚ)-r)*(((b+h : ℕ) : ℚ)-r) :=
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast har))
          (sub_nonneg.mpr (by exact_mod_cast hbh))
      apply (mul_le_mul_iff_right₀ (show 0 < ((r : ℚ)+1)^2 by positivity)).mp
      calc
        _ = (C a (r+1)*((r : ℚ)+1))*(C (b+h) (r+1)*((r : ℚ)+1)) := by ring
        _ = (C a r*C (b+h) r)*(((a : ℚ)-r)*(((b+h : ℕ) : ℚ)-r)) := by rw [hA,hB]; ring
        _ ≤ (C (a+h) r*C b r)*(((a : ℚ)-r)*(((b+h : ℕ) : ℚ)-r)) :=
          mul_le_mul_of_nonneg_right ih hfa
        _ ≤ (C (a+h) r*C b r)*((((a+h : ℕ) : ℚ)-r)*((b : ℚ)-r)) :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg (C_nonneg _ _) (C_nonneg _ _))
        _ = (C (a+h) (r+1)*((r : ℚ)+1))*(C b (r+1)*((r : ℚ)+1)) := by rw [hD,hE]; ring
        _ = _ := by ring
    · rw [C_zero a (r+1) (by omega), zero_mul]
      exact mul_nonneg (C_nonneg _ _) (C_nonneg _ _)

def mass (w : ℕ → ℚ) (r s : ℕ) : ℚ := w s * C (2*s) r

def psum (a : ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, a i

def mom1 (a : ℕ → ℚ) (t : ℕ) : ℚ :=
  ∑ i ∈ range (t+1), ((t : ℚ)-i)*a i

def mom2 (a : ℕ → ℚ) (t : ℕ) : ℚ :=
  ∑ i ∈ range (t+1), ((t : ℚ)-i)^2*a i

def leading (w : ℕ → ℚ) (M r : ℕ) : ℚ := psum (mass w r) (M+1)

lemma mass_nonneg (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (r s : ℕ) :
    0 ≤ mass w r s := mul_nonneg (hw s) (C_nonneg _ _)

lemma leading_nonneg (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (M r : ℕ) :
    0 ≤ leading w M r := by
  unfold leading psum
  exact sum_nonneg fun i _ => mass_nonneg w hw r i

lemma shift_sum_le (a : ℕ → ℚ) (ha : ∀ i, 0 ≤ a i) (n d : ℕ) :
    (∑ i ∈ range n, a (i+d)) ≤ psum a (n+d) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, Nat.zero_add, psum]
    exact sum_nonneg fun i _ => ha i
  | succ n ih =>
    unfold psum at *
    rw [sum_range_succ, show n+1+d=n+d+1 by omega, sum_range_succ]
    exact add_le_add_left ih _

/-- Exact finite lower-prefix domination: stronger than the power tail in #158. -/
theorem prefix_bound (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (M r t : ℕ) (ht : t ≤ M) :
    C (2*M) r * psum (mass w r) (t+1) ≤ leading w M r * C (2*t) r := by
  let d := M-t
  have hlen : t+1+d=M+1 := by dsimp [d]; omega
  have hpoint : ∀ s ∈ range (t+1),
      C (2*M) r * mass w r s ≤ C (2*t) r * mass w r (s+d) := by
    intro s hs
    have hst : s ≤ t := by have := mem_range.mp hs; omega
    have h := choose_shift_cross (2*s) (2*t) (2*d) r (by omega)
    have he : 2*t+2*d=2*M := by dsimp [d]; omega
    rw [he, show 2*s+2*d=2*(s+d) by omega] at h
    have hm : w s ≤ w (s+d) := hmono (by omega)
    unfold mass
    calc
      _ = w s*(C (2*s) r*C (2*M) r) := by ring
      _ ≤ w s*(C (2*(s+d)) r*C (2*t) r) := mul_le_mul_of_nonneg_left h (hw s)
      _ ≤ w (s+d)*(C (2*(s+d)) r*C (2*t) r) :=
        mul_le_mul_of_nonneg_right hm (mul_nonneg (C_nonneg _ _) (C_nonneg _ _))
      _ = _ := by ring
  have hshift := shift_sum_le (mass w r) (mass_nonneg w hw r) (t+1) d
  rw [hlen] at hshift
  calc
    _ = ∑ s ∈ range (t+1), C (2*M) r*mass w r s := by rw [psum, mul_sum]
    _ ≤ ∑ s ∈ range (t+1), C (2*t) r*mass w r (s+d) := sum_le_sum hpoint
    _ = C (2*t) r*(∑ s ∈ range (t+1), mass w r (s+d)) := by rw [mul_sum]
    _ ≤ C (2*t) r*psum (mass w r) (M+1) :=
      mul_le_mul_of_nonneg_left hshift (C_nonneg _ _)
    _ = _ := by unfold leading; ring

lemma mom1_succ (a : ℕ → ℚ) (t : ℕ) :
    mom1 a (t+1) = mom1 a t + psum a (t+1) := by
  unfold mom1 psum
  rw [sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, add_zero]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

lemma mom2_succ (a : ℕ → ℚ) (t : ℕ) :
    mom2 a (t+1) = mom2 a t + 2*mom1 a t + psum a (t+1) := by
  unfold mom2 mom1 psum
  rw [sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, add_zero]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

lemma pair1 (t r : ℕ) :
    2*C (2*t) r ≤ C (2*(t+1)) (r+1)-C (2*t) (r+1) := by
  have h := C_pascal (2*t) r
  have h' := C_pascal (2*t+1) r
  rw [show 2*t+1+1=2*(t+1) by omega] at h'
  linarith only [h,h',C_mono (2*t) (2*t+1) r (by omega)]

lemma pair2 (t r : ℕ) :
    4*(C (2*t) (r+1)+C (2*t) r) ≤
      (2*C (2*(t+1)) (r+2)+C (2*(t+1)) (r+1)) -
        (2*C (2*t) (r+2)+C (2*t) (r+1)) := by
  have h := C_pascal (2*t) r
  have h' := C_pascal (2*t+1) r
  have g := C_pascal (2*t) (r+1)
  have g' := C_pascal (2*t+1) (r+1)
  rw [show 2*t+1+1=2*(t+1) by omega] at h' g'
  linarith only [h,h',g,g',C_mono (2*t) (2*t+1) r (by omega)]

/-- Exact finite first-moment envelope, valid for every partial prefix t. -/
theorem first_exact (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (M r t : ℕ) (ht : t ≤ M) :
    2*C (2*M) r*mom1 (mass w r) t ≤ leading w M r*C (2*t) (r+1) := by
  induction t with
  | zero =>
    simp [mom1]
    exact mul_nonneg (leading_nonneg w hw M r) (C_nonneg _ _)
  | succ t ih =>
    have hi := ih (by omega)
    have hp := prefix_bound w hw hmono M r t (by omega)
    have h := mul_le_mul_of_nonneg_left (pair1 t r) (leading_nonneg w hw M r)
    rw [mom1_succ]
    nlinarith only [hi,hp,h]

/-- Exact finite second-moment envelope; no integration or independence. -/
theorem second_exact (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (M r t : ℕ) (ht : t ≤ M) :
    4*C (2*M) r*mom2 (mass w r) t ≤
      leading w M r*(2*C (2*t) (r+2)+C (2*t) (r+1)) := by
  induction t with
  | zero =>
    simp [mom2]
    exact mul_nonneg (leading_nonneg w hw M r)
      (add_nonneg (mul_nonneg (by norm_num) (C_nonneg _ _)) (C_nonneg _ _))
  | succ t ih =>
    have hi := ih (by omega)
    have hp := prefix_bound w hw hmono M r t (by omega)
    have hf := first_exact w hw hmono M r t (by omega)
    have h := mul_le_mul_of_nonneg_left (pair2 t r) (leading_nonneg w hw M r)
    rw [mom2_succ]
    nlinarith only [hi,hp,hf,h]

/-- The exact first gap moment used by the quadratic edge of #158. -/
theorem first_bound (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (M r : ℕ) (hr : r ≤ 2*M) :
    ((r : ℚ)+1)*mom1 (mass w r) M ≤ (M : ℚ)*leading w M r := by
  have h := first_exact w hw hmono M r M le_rfl
  have hc := C_pos (2*M) r hr
  have hs := C_step (2*M) r hr
  push_cast at hs
  have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (r : ℚ)+1 by positivity)
  have he := congrArg (fun x : ℚ => leading w M r*x) hs
  have hn := mul_nonneg (mul_nonneg (leading_nonneg w hw M r) hc.le)
    (show 0 ≤ (r : ℚ) by positivity)
  apply (mul_le_mul_iff_right₀ hc).mp
  nlinarith only [hp,he,hn]

/-- The exact second gap moment used by the quadratic edge of #158. -/
theorem second_bound (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (M r : ℕ) (hr : r ≤ 2*M) :
    ((r : ℚ)+1)*((r : ℚ)+2)*mom2 (mass w r) M ≤
      2*(M : ℚ)^2*leading w M r := by
  have h := second_exact w hw hmono M r M le_rfl
  have hc := C_pos (2*M) r hr
  have hL := leading_nonneg w hw M r
  by_cases hr' : r+1 ≤ 2*M
  · have hs1 := C_step (2*M) r hr
    have hs2 := C_step (2*M) (r+1) hr'
    push_cast at hs1 hs2
    have hE : ((r : ℚ)+2)*(2*C (2*M) (r+2)+C (2*M) (r+1)) =
        C (2*M) (r+1)*(4*(M : ℚ)-r) := by
      nlinarith only [hs2]
    have hE' : ((r : ℚ)+1)*((r : ℚ)+2)*(2*C (2*M) (r+2)+C (2*M) (r+1)) =
        C (2*M) r*((2*(M : ℚ)-r)*(4*(M : ℚ)-r)) := by
      calc
        _ = ((r : ℚ)+1)*(((r : ℚ)+2)*(2*C (2*M) (r+2)+C (2*M) (r+1))) := by ring
        _ = (C (2*M) (r+1)*((r : ℚ)+1))*(4*(M : ℚ)-r) := by rw [hE]; ring
        _ = _ := by rw [hs1]; ring
    have hrQ : (r : ℚ) ≤ 2*(M : ℚ) := by exact_mod_cast hr
    have hM : 0 ≤ (M : ℚ) := by positivity
    have hr0 : 0 ≤ (r : ℚ) := by positivity
    have hprod : (2*(M : ℚ)-r)*(4*(M : ℚ)-r) ≤ 8*(M : ℚ)^2 := by
      calc
        _ ≤ (2*(M : ℚ))*(4*(M : ℚ)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        _ = _ := by ring
    have hB := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod hc.le) hL
    have hp := mul_le_mul_of_nonneg_left h
      (show 0 ≤ ((r : ℚ)+1)*((r : ℚ)+2) by positivity)
    have he := congrArg (fun x : ℚ => leading w M r*x) hE'
    apply (mul_le_mul_iff_right₀ hc).mp
    nlinarith only [hp,he,hB]
  · rw [C_zero (2*M) (r+1) (by omega), C_zero (2*M) (r+2) (by omega)] at h
    have hG : mom2 (mass w r) M ≤ 0 := by
      apply (mul_le_mul_iff_right₀ (show 0 < 4*C (2*M) r from mul_pos (by norm_num) hc)).mp
      simpa using h
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hG).trans
      (mul_nonneg (by positivity) hL)

/-- The zero-index leading law has mean gap at most M/2 by reflection. -/
theorem first_zero (w : ℕ → ℚ) (hmono : Monotone w) (M : ℕ) :
    2*mom1 (mass w 0) M ≤ (M : ℚ)*leading w M 0 := by
  have hm : mass w 0 = w := by funext i; simp [mass,C]
  rw [hm]
  unfold leading
  rw [hm]
  unfold mom1 psum
  have hf : (∑ i ∈ range (M+1), ((M : ℚ)-i)*w i) =
      ∑ i ∈ range (M+1), (i : ℚ)*w (M-i) := by
    rw [← sum_flip (fun i => ((M : ℚ)-i)*w i)]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ M := by have := mem_range.mp hi; omega
    rw [Nat.cast_sub hi']
    ring
  have hwflip : (∑ i ∈ range (M+1), (M : ℚ)*w (M-i)) =
      ∑ i ∈ range (M+1), (M : ℚ)*w i :=
    sum_flip (fun i => (M : ℚ)*w i)
  have hp : ∀ i ∈ range (M+1),
      2*(((M : ℚ)-i)*w i+(i : ℚ)*w (M-i)) ≤
        (M : ℚ)*w i+(M : ℚ)*w (M-i) := by
    intro i hi
    have hi' : i ≤ M := by have := mem_range.mp hi; omega
    by_cases h : i ≤ M-i
    · have hq : (i : ℚ) ≤ ((M-i : ℕ) : ℚ) := by exact_mod_cast h
      rw [Nat.cast_sub hi'] at hq
      nlinarith only [mul_nonneg (show 0 ≤ (M : ℚ)-2*i by linarith)
        (sub_nonneg.mpr (hmono h))]
    · have h' : M-i ≤ i := by omega
      have hq : ((M-i : ℕ) : ℚ) ≤ (i : ℚ) := by exact_mod_cast h'
      rw [Nat.cast_sub hi'] at hq
      nlinarith only [mul_nonneg (show 0 ≤ 2*(i : ℚ)-M by linarith)
        (sub_nonneg.mpr (hmono h'))]
  have hsum : 2*((∑ i ∈ range (M+1), ((M : ℚ)-i)*w i) +
      (∑ i ∈ range (M+1), (i : ℚ)*w (M-i))) ≤
        (∑ i ∈ range (M+1), (M : ℚ)*w i) +
        (∑ i ∈ range (M+1), (M : ℚ)*w (M-i)) := by
    calc
      _ = ∑ i ∈ range (M+1), 2*(((M : ℚ)-i)*w i+(i : ℚ)*w (M-i)) := by
        rw [← sum_add_distrib, mul_sum]
      _ ≤ ∑ i ∈ range (M+1), ((M : ℚ)*w i+(M : ℚ)*w (M-i)) :=
        sum_le_sum hp
      _ = _ := sum_add_distrib
  rw [← hf, hwflip] at hsum
  have hright : (∑ i ∈ range (M+1), (M : ℚ)*w i) =
      (M : ℚ)*(∑ i ∈ range (M+1), w i) := (mul_sum _ _ _).symm
  rw [hright] at hsum
  linarith only [hsum]

/-- The next leading coefficient is exactly the first gap payment. -/
theorem leading_step (w : ℕ → ℚ) (M r : ℕ) :
    ((r : ℚ)+1)*leading w M (r+1) =
      (2*(M : ℚ)-r)*leading w M r-2*mom1 (mass w r) M := by
  unfold leading psum mom1 mass
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h : r ≤ 2*i
  · have hs := C_step (2*i) r h
    push_cast at hs
    calc
      _ = w i*(C (2*i) (r+1)*((r : ℚ)+1)) := by ring
      _ = _ := by rw [hs]; ring
  · rw [C_zero (2*i) r (by omega), C_zero (2*i) (r+1) (by omega)]
    ring

/-- Forward leading ratio in #158, cleared of all positive denominators. -/
theorem leading_forward (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (M r : ℕ) (hr : r ≤ 2*M) :
    (((r : ℚ)+1)*(2*(M : ℚ)-r)-2*(M : ℚ))*leading w M r ≤
      ((r : ℚ)+1)^2*leading w M (r+1) := by
  have h := first_bound w hw hmono M r hr
  have hs := congrArg (fun x : ℚ => ((r : ℚ)+1)*x) (leading_step w M r)
  nlinarith only [h,hs]

theorem leading_forward_zero (w : ℕ → ℚ) (hmono : Monotone w) (M : ℕ) :
    (M : ℚ)*leading w M 0 ≤ leading w M 1 := by
  have h := first_zero w hmono M
  have hs := leading_step w M 0
  norm_num at hs
  nlinarith only [h,hs]

/-- Literal partition-count weights of the positive-core edge expansion. -/
noncomputable def sourceWeight (s : ℕ) : ℚ := BinaryResearch.b (s+1)

lemma sourceWeight_nonneg (s : ℕ) : 0 ≤ sourceWeight s := by
  unfold sourceWeight
  exact_mod_cast BinaryResearch.b_nonneg (s+1)

lemma sourceWeight_mono : Monotone sourceWeight := by
  intro a b hab
  unfold sourceWeight
  exact_mod_cast BinaryResearch.b_mono (show a+1 ≤ b+1 by omega)

theorem source_gap_moments (M r : ℕ) (hr : r ≤ 2*M) :
    ((r : ℚ)+1)*mom1 (mass sourceWeight r) M ≤ (M : ℚ)*leading sourceWeight M r ∧
    ((r : ℚ)+1)*((r : ℚ)+2)*mom2 (mass sourceWeight r) M ≤
      2*(M : ℚ)^2*leading sourceWeight M r :=
  ⟨first_bound sourceWeight sourceWeight_nonneg sourceWeight_mono M r hr,
   second_bound sourceWeight sourceWeight_nonneg sourceWeight_mono M r hr⟩

theorem source_leading_forward (M r : ℕ) (hr : r ≤ 2*M) :
    (((r : ℚ)+1)*(2*(M : ℚ)-r)-2*(M : ℚ))*leading sourceWeight M r ≤
      ((r : ℚ)+1)^2*leading sourceWeight M (r+1) :=
  leading_forward sourceWeight sourceWeight_nonneg sourceWeight_mono M r hr

theorem source_leading_forward_zero (M : ℕ) :
    (M : ℚ)*leading sourceWeight M 0 ≤ leading sourceWeight M 1 :=
  leading_forward_zero sourceWeight sourceWeight_mono M

end Swarm.BBFM7.LiteralEdgeMoments

#print axioms Swarm.BBFM7.LiteralEdgeMoments.source_gap_moments
#print axioms Swarm.BBFM7.LiteralEdgeMoments.source_leading_forward
