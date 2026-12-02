import BBFM.Binary.Unimodality.PackedPolynomial
import Mathlib.Tactic

/-!
Packed fixed-point replay primitives for the coarse central certificates.
The guard bit is tested simultaneously in every digit. The floor of a
carry-free product is obtained by one shift and one mask.
The deficit estimate charges the sum of the two distinct neighbor errors
against the single missing mass, rather than paying a coordinate budget
at every coefficient.
-/

namespace Swarm.BBFM7.CentralPackedReplay

open scoped BigOperators

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def digit (w x i : ℕ) : ℕ := x / (2^w)^i % 2^w

lemma digit_bit (w x i k : ℕ) :
    (digit w x i).testBit k = (decide (k < w) && x.testBit (k+w*i)) := by
  unfold digit
  rw [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

/-- The fast geometric repeated-digit integer equals the ordinary digit list. -/
def repeatDigits (b a n : ℕ) : ℕ := ((b^n-1)/(b-1))*a

private lemma rep_add (b n : ℕ) (hb : 1 < b) :
    Nat.ofDigits b (List.replicate n 1)*(b-1)+1 = b^n := by
  induction n with
  | zero => simp [Nat.ofDigits]
  | succ n ih =>
    simp only [List.replicate_succ, Nat.ofDigits, Nat.cast_id, pow_succ]
    have he : b-1+1 = b := by omega
    calc
      _ = (b-1+1) + b*(Nat.ofDigits b (List.replicate n 1)*(b-1)) := by ring
      _ = b*(Nat.ofDigits b (List.replicate n 1)*(b-1)+1) := by rw [he]; ring
      _ = _ := by rw [ih]; ring

private lemma rep_scale (b a n : ℕ) :
    Nat.ofDigits b (List.replicate n a) =
      a * Nat.ofDigits b (List.replicate n 1) := by
  induction n with
  | zero => simp [Nat.ofDigits]
  | succ n ih =>
    simp only [List.replicate_succ, Nat.ofDigits, Nat.cast_id, ih]
    ring

theorem repeatDigits_eq (b a n : ℕ) (hb : 1 < b) :
    repeatDigits b a n = Nat.ofDigits b (List.replicate n a) := by
  have h := rep_add b n hb
  have hp : Nat.ofDigits b (List.replicate n 1)*(b-1) = b^n-1 := by omega
  unfold repeatDigits
  rw [← hp, Nat.mul_div_cancel _ (by omega : 0 < b-1), rep_scale]
  rw [one_mul]
  exact (Nat.mul_comm _ _).trans (rep_scale b a n).symm

private lemma radix_gt_one (w : ℕ) (hw : 0 < w) : 1 < (2 : ℕ)^w := by
  have h : (2 : ℕ)^1 ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
  norm_num at h
  omega

theorem repeat_digit (w a n i : ℕ) (hw : 0 < w) (ha : a < 2^w)
    (hi : i < n) :
    digit w (repeatDigits (2^w) a n) i = a := by
  rw [repeatDigits_eq _ _ _ (radix_gt_one w hw)]
  unfold digit
  have hmem : ∀ x ∈ List.replicate n a, x < 2^w :=
    fun x hx => (List.eq_of_mem_replicate hx) ▸ ha
  rw [← BinaryCertificate.getD_eq_packed_digit
    (List.replicate n a) (2^w) (Nat.two_pow_pos _) hmem i]
  simp [List.getElem?_replicate, hi]

/-- The low part of each shifted digit is retained, with no spill from the
next digit. Width w and shift p are independent. -/
def floorPacked (w p n x : ℕ) : ℕ :=
  (x >>> p) &&& repeatDigits (2^w) (2^(w-p)-1) n

theorem floorPacked_digit (w p n x i : ℕ) (hw : 0 < w)
    (hp : p ≤ w) (hi : i < n) :
    digit w (floorPacked w p n x) i = digit w x i / 2^p := by
  have ha : 2^(w-p)-1 < (2 : ℕ)^w := by
    have hh : (2 : ℕ)^(w-p) ≤ 2^w :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have ht : 0 < (2 : ℕ)^(w-p) := Nat.two_pow_pos _
    omega
  have hm := repeat_digit w (2^(w-p)-1) n i hw ha hi
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit, Nat.testBit_div_two_pow, digit_bit]
  unfold floorPacked
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hk : k < w
  · have hmask := congrArg (fun t : ℕ => t.testBit k) hm
    rw [digit_bit, Nat.testBit_two_pow_sub_one] at hmask
    simp only [hk, decide_true, Bool.true_and] at hmask
    rw [hmask]
    have he : k+p < w ↔ k < w-p := by omega
    have hidx : p+(k+w*i) = k+p+w*i := by omega
    simp only [hk, decide_true, Bool.true_and, he, hidx]
    exact Bool.and_comm _ _
  · have hk' : ¬ k+p < w := by omega
    simp [hk, hk']

def guardMask (w n : ℕ) : ℕ := repeatDigits (2^w) (2^(w-1)) n

theorem guard_digit (w n x i : ℕ) (hw : 0 < w) (hi : i < n)
    (hcheck : x &&& guardMask w n = guardMask w n) :
    2^(w-1) ≤ digit w x i := by
  have hlt : (2 : ℕ)^(w-1) < 2^w := by
    have he : (2 : ℕ)^w = 2^(w-1)*2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [he]
    have hh : 0 < (2 : ℕ)^(w-1) := Nat.two_pow_pos _
    omega
  have hm : digit w (guardMask w n) i = 2^(w-1) :=
    repeat_digit w _ n i hw hlt hi
  have hkw : w-1 < w := by omega
  have hmask := congrArg (fun t : ℕ => t.testBit (w-1)) hm
  rw [digit_bit, Nat.testBit_two_pow_self] at hmask
  simp only [hkw, decide_true, Bool.true_and] at hmask
  have h := congrArg (fun t : ℕ => t.testBit (w-1+w*i)) hcheck
  rw [Nat.testBit_and, hmask] at h
  simp only [Bool.and_true] at h
  apply Nat.ge_two_pow_of_testBit
  rw [digit_bit, h]
  simp [hkw]

/-- If the packed integer represents the offset digits of signed residuals,
one mask equality proves nonnegativity at all positions. -/
theorem signed_guard_sound (w n x : ℕ) (r : ℕ → ℤ) (hw : 0 < w)
    (hdigit : ∀ i < n, (digit w x i : ℤ) = (2^(w-1) : ℕ) + r i)
    (hcheck : x &&& guardMask w n = guardMask w n) :
    ∀ i < n, 0 ≤ r i := by
  intro i hi
  have h := guard_digit w n x i hw hi hcheck
  have hz : ((2^(w-1) : ℕ) : ℤ) ≤ (digit w x i : ℤ) := by exact_mod_cast h
  rw [hdigit i hi] at hz
  omega

/-- The packed sum can be checked with one remainder when the digit sum is
below b-1. No list of per-coordinate normalization errors is needed. -/
theorem sum_mod (b : ℕ) (hb : 1 < b) (a : List ℕ) :
    Nat.ofDigits b a % (b-1) = a.sum % (b-1) := by
  have hmod : b % (b-1) = 1 % (b-1) := by
    have he : b = 1+(b-1) := by omega
    conv_lhs => rw [he]
    simp [Nat.add_mod]
  induction a with
  | nil => simp [Nat.ofDigits]
  | cons x a ih =>
    simp only [Nat.ofDigits, Nat.cast_id, List.sum_cons]
    rw [Nat.add_mod, Nat.mul_mod, hmod, ih, ← Nat.mul_mod, one_mul, ← Nat.add_mod]

/-- For a nonnegative subprobability lower array the two distinct missing
neighbor masses are paid by the total deficit just once. -/
theorem deficit_pair {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p l : ι → ℝ) (h : ∀ i ∈ s, l i ≤ p i)
    (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    (p i-l i)+(p j-l j) ≤ ∑ k ∈ s, (p k-l k) := by
  have hsub : ({i,j} : Finset ι) ⊆ s := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k hk _ => sub_nonneg.mpr (h k hk))
  have hpair : ∑ k ∈ ({i,j} : Finset ι), (p k-l k) =
      (p i-l i)+(p j-l j) := by
    simp [hij]
    ring
  rw [hpair] at hh
  exact hh

theorem curvature_deficit (p l : ℤ → ℝ) (j : ℤ) (E : ℝ)
    (hc : l j ≤ p j)
    (he : (p (j-1)-l (j-1))+(p (j+1)-l (j+1)) ≤ E) :
    2*l j-l (j-1)-l (j+1)-E ≤ 2*p j-p (j-1)-p (j+1) := by
  linarith

end Swarm.BBFM7.CentralPackedReplay

#print axioms Swarm.BBFM7.CentralPackedReplay.floorPacked_digit
#print axioms Swarm.BBFM7.CentralPackedReplay.signed_guard_sound
#print axioms Swarm.BBFM7.CentralPackedReplay.curvature_deficit
