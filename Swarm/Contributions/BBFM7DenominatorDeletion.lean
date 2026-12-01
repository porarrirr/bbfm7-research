import Swarm.Contributions.BBFM7ActualCenteredBits

/-!
The literal source path is a deletion of factors from the full binary
denominator. Unlike marginal capacity, the true conditional carry constraint
is sufficient to control every modulus loss simultaneously.
-/

open Finset
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss
open Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits

namespace Swarm.BBFM7.DenominatorDeletion

noncomputable section

def Valid : ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop
  | 0, _, _, _ => True
  | d+1, m, a, l =>
    (m-a ≤ l 0 ∧ l 0 ≤ m) ∧
      Valid d (m/2) ((m-l 0)/2) (fun i => l (i+1))

/-- Both endpoints of the literal support, not just the upper capacity. -/
theorem conditional_mono_supported (m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (f g : ℕ → ℝ)
    (h : ∀ l, m-a ≤ l → l ≤ m → f l ≤ g l) :
    conditional m a b z f ≤ conditional m a b z g := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (normalizer_pos m a b ha z hz).le
  unfold weighted
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (h (m-a+i) (by omega) (by omega))
    (excessWeight_nonneg m a b z hz i)

theorem joint_mono_valid (d m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 ≤ z) (f g : (ℕ → ℕ) → ℝ)
    (h : ∀ l, Valid d m a l → f l ≤ g l) :
    jointExpect d m a b z f ≤ jointExpect d m a b z g := by
  induction d generalizing m a b z f g with
  | zero => exact h _ trivial
  | succ d ih =>
    simp only [jointExpect]
    apply conditional_mono_supported m a b ha z hz
    intro l hlo hhi
    apply ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)
    intro tail ht
    exact h (consLag l tail) ⟨⟨hlo,hhi⟩,ht⟩

theorem zero_valid (d m : ℕ) : Valid d m m (fun _ => 0) := by
  induction d generalizing m with
  | zero => trivial
  | succ d ih =>
    change (m-m ≤ 0 ∧ 0 ≤ m) ∧
      Valid d (m/2) ((m-0)/2) (fun _ => 0)
    exact ⟨⟨by omega,Nat.zero_le _⟩,by simpa only [Nat.sub_zero] using ih (m/2)⟩

def shift (A : ℕ → ℝ) : ℕ → ℝ := fun i => A (i+1)

def refProd : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, _ => 1
  | d+1, m, A => A 0^(2*m) * refProd d (m/2) (shift A)

def pathProd : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ) → ℝ
  | 0, _, _, _ => 1
  | d+1, m, A, l => A 0^(2*(m-l 0))*A 1^(l 0) *
      pathProd d (m/2) (shift A) (fun i => l (i+1))

/-- The incoming binary digit e is precisely the additional denominator
exponent at the present stride. The final digit is retained. -/
def denProd : ℕ → ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, e, A => A 0^e
  | d+1, m, e, A => A 0^(2*m+e) *
      denProd d (m/2) (m%2) (shift A)

def digitProd : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, _ => 1
  | d+1, m, A => A 1^(m%2)*digitProd d (m/2) (shift A)

def allDigits : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | d+1, A => A 1*allDigits d (shift A)

theorem refProd_nonneg (d m : ℕ) (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) :
    0 ≤ refProd d m A := by
  induction d generalizing m A with
  | zero => simp [refProd]
  | succ d ih =>
    exact mul_nonneg (pow_nonneg (hA 0) _)
      (ih (m/2) (shift A) (fun i => hA (i+1)))

theorem denProd_nonneg (d m e : ℕ) (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) :
    0 ≤ denProd d m e A := by
  induction d generalizing m e A with
  | zero => exact pow_nonneg (hA 0) _
  | succ d ih =>
    exact mul_nonneg (pow_nonneg (hA 0) _)
      (ih (m/2) (m%2) (shift A) (fun i => hA (i+1)))

theorem allDigits_nonneg (d : ℕ) (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) :
    0 ≤ allDigits d A := by
  induction d generalizing A with
  | zero => simp [allDigits]
  | succ d ih =>
    exact mul_nonneg (hA 1) (ih (shift A) (fun i => hA (i+1)))

theorem pow_antitone (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (a b : ℕ) (hab : a ≤ b) : x^b ≤ x^a := by
  have hp (n : ℕ) : x^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        _ ≤ 1*1 := mul_le_mul ih hx1 hx (by norm_num)
        _ = _ := by ring
  calc
    x^b = x^a*x^(b-a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    _ ≤ x^a*1 := mul_le_mul_of_nonneg_left (hp _) (pow_nonneg hx _)
    _ = _ := mul_one _

theorem denProd_eq (d m e : ℕ) (A : ℕ → ℝ) :
    denProd d m e A = A 0^e * refProd d m A * digitProd d m A := by
  induction d generalizing m e A with
  | zero => simp [denProd, refProd, digitProd]
  | succ d ih =>
    simp only [denProd, refProd, digitProd, ih, shift, pow_add]
    ring

theorem allDigits_le_digitProd (d m : ℕ) (A : ℕ → ℝ)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 1) :
    allDigits d A ≤ digitProd d m A := by
  induction d generalizing m A with
  | zero => rfl
  | succ d ih =>
    change A 1*allDigits d (shift A) ≤ A 1^(m%2)*digitProd d (m/2) (shift A)
    have h := pow_antitone (A 1) (hA 1).1 (hA 1).2 (m%2) 1 (by omega)
    rw [pow_one] at h
    exact mul_le_mul h (ih (m/2) (shift A) (fun i => hA (i+1)))
      (allDigits_nonneg d (shift A) (fun i => (hA (i+1)).1))
      (pow_nonneg (hA 1).1 _)

theorem refProd_eq_zero_path (d m : ℕ) (A : ℕ → ℝ) :
    refProd d m A = pathProd d m A (fun _ => 0) := by
  induction d generalizing m A with
  | zero => rfl
  | succ d ih => simp [refProd, pathProd, ih]

/-- The incoming merged factors from the parent are paid at the NEXT
stride. The exact inequality r <= 2(m-a)+e is preserved by the literal
child cutoff (m-l)/2, including the parity bit. -/
theorem den_le_incoming (d m a e r : ℕ) (A : ℕ → ℝ) (l : ℕ → ℕ)
    (ha : a ≤ m) (hm : m < 2^d) (hr : r ≤ 2*(m-a)+e)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 1) (hl : Valid d m a l) :
    denProd d m e A ≤ A 0^r*pathProd d m A l := by
  induction d generalizing m a e r A l with
  | zero =>
    have hz : m = 0 := by simpa using hm
    have he : r ≤ e := by omega
    simpa only [denProd, pathProd, mul_one] using
      pow_antitone (A 0) (hA 0).1 (hA 0).2 r e he
  | succ d ih =>
    obtain ⟨⟨hlo,hhi⟩,ht⟩ := hl
    have hd : m/2 < 2^d := by rw [pow_succ] at hm; omega
    have hcarry : l 0 ≤ 2*(m/2-(m-l 0)/2)+m%2 := by omega
    have hc := ih (m/2) ((m-l 0)/2) (m%2) (l 0)
      (shift A) (fun i => l (i+1)) (by omega) hd hcarry
      (fun i => hA (i+1)) ht
    have hroot : r+2*(m-l 0) ≤ 2*m+e := by omega
    calc
      denProd (d+1) m e A = A 0^(2*m+e) *
          denProd d (m/2) (m%2) (shift A) := rfl
      _ ≤ A 0^(r+2*(m-l 0)) *
          ((shift A) 0^(l 0)*pathProd d (m/2) (shift A) (fun i => l (i+1))) :=
        mul_le_mul (pow_antitone (A 0) (hA 0).1 (hA 0).2 _ _ hroot)
          hc (denProd_nonneg d (m/2) (m%2) (shift A) (fun i => (hA (i+1)).1))
          (pow_nonneg (hA 0).1 _)
      _ = A 0^r * pathProd (d+1) m A l := by
        simp only [shift,pathProd,pow_add]
        ring

/-- Exact binary-digit reference modulus, for every supported path. -/
theorem actual_deletion_product (d m : ℕ) (A : ℕ → ℝ) (l : ℕ → ℕ)
    (hm : m < 2^d) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 1)
    (hl : Valid d m m l) :
    refProd d m A*digitProd d m A ≤ pathProd d m A l := by
  have h := den_le_incoming d m m 0 0 A l le_rfl hm (by simp) hA hl
  simpa only [denProd_eq,pow_zero,one_mul] using h

theorem actual_all_digits_product (d m : ℕ) (A : ℕ → ℝ) (l : ℕ → ℕ)
    (hm : m < 2^d) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 1)
    (hl : Valid d m m l) :
    refProd d m A*allDigits d A ≤ pathProd d m A l :=
  (mul_le_mul_of_nonneg_left (allDigits_le_digitProd d m A hA)
    (refProd_nonneg d m A (fun i => (hA i).1))).trans
      (actual_deletion_product d m A l hm hA hl)

end

end Swarm.BBFM7.DenominatorDeletion

#print axioms Swarm.BBFM7.DenominatorDeletion.joint_mono_valid
#print axioms Swarm.BBFM7.DenominatorDeletion.actual_deletion_product
