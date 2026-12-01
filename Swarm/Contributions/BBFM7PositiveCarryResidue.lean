import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Positive dyadic residue factorization of the carry-constrained prefix law.
Every allowed finite lag vector has unique residue digits and nonnegative
quotient increments. The pointwise product and score factor exactly on
these coordinates. The finite rectangle moment identities and positive
two-branch residue update need neither differentiation nor signed series.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.PositiveCarryResidue

def radix (h i : ℕ) : ℕ := 2^(h-i)

theorem radix_pos (h i : ℕ) : 0 < radix h i := by
  unfold radix
  positivity

theorem radix_step (h i : ℕ) (hi : i < h) :
    radix h i = 2*radix h (i+1) := by
  unfold radix
  rw [show h-i = (h-(i+1))+1 by omega, pow_succ']

def carryBit (e a b : ℕ) : ℕ := if a ≤ 2*b+e then 0 else 1

/-- The exact carry constraint becomes a single lower bound on quotients.
The residue correction is either zero or one, even for odd rows. -/
theorem carry_iff (d e a b q r : ℕ) (he : e ≤ 1)
    (ha : a < 2*d) (hb : b < d) :
    2*d*q+a ≤ 2*(d*r+b)+e ↔ q+carryBit e a b ≤ r := by
  have hb' : 2*b+e < 2*d := by omega
  rw [show 2*(d*r+b)+e = 2*d*r+(2*b+e) by ring]
  by_cases h : a ≤ 2*b+e
  · simp only [carryBit, ite_eq_left h, add_zero]
    constructor
    · intro hp
      by_contra! hn
      have hm := Nat.mul_le_mul_left (2*d) (show r+1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    · intro hp
      have hm := Nat.mul_le_mul_left (2*d) hp
      omega
  · simp only [carryBit, ite_eq_right h]
    constructor
    · intro hp
      by_contra! hn
      have hm := Nat.mul_le_mul_left (2*d) (show r ≤ q by omega)
      omega
    · intro hp
      have hm := Nat.mul_le_mul_left (2*d) hp
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega

/-- Literal retained-index constraint from the binary path recurrence. -/
theorem retained_to_lag (m j k : ℕ) (hj : j ≤ m) (hk : k ≤ m/2) :
    k ≤ j/2 ↔ m-j ≤ 2*(m/2-k)+m%2 := by omega

def quotient (h : ℕ) (l : ℕ → ℕ) (i : ℕ) : ℕ :=
  l i / radix h i

def residue (h : ℕ) (l : ℕ → ℕ) (i : ℕ) : ℕ :=
  l i % radix h i

lemma residue_lt (h : ℕ) (l : ℕ → ℕ) (i : ℕ) :
    residue h l i < radix h i :=
  Nat.mod_lt _ (radix_pos h i)

lemma decompose (h : ℕ) (l : ℕ → ℕ) (i : ℕ) :
    l i = radix h i*quotient h l i+residue h l i := by
  simpa [quotient, residue, Nat.mul_comm] using
    (Nat.div_add_mod (l i) (radix h i)).symm

lemma radix_unique (d q r a b : ℕ) (ha : a < d) (hb : b < d)
    (he : d*q+a = d*r+b) : q = r ∧ a = b := by
  have hq : q = r := by
    rcases lt_trichotomy q r with h | h | h
    · have hm := Nat.mul_le_mul_left d (show q+1 ≤ r by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    · exact h
    · have hm := Nat.mul_le_mul_left d (show r+1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  subst r
  exact ⟨rfl, by omega⟩

def CarryOK (h : ℕ) (eps l : ℕ → ℕ) : Prop :=
  ∀ i < h, l i ≤ 2*l (i+1)+eps i

def DigitsOK (h : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i ≤ h, a i < radix h i

theorem lag_carry_iff (h : ℕ) (eps l : ℕ → ℕ) (i : ℕ)
    (hi : i < h) (he : eps i ≤ 1) :
    l i ≤ 2*l (i+1)+eps i ↔
      quotient h l i + carryBit (eps i) (residue h l i)
        (residue h l (i+1)) ≤ quotient h l (i+1) := by
  have ha : residue h l i < 2*radix h (i+1) := by
    rw [← radix_step h i hi]
    exact residue_lt h l i
  have hb := residue_lt h l (i+1)
  rw [decompose h l i, decompose h l (i+1), radix_step h i hi]
  exact carry_iff _ _ _ _ _ _ he ha hb

def forced (eps a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => carryBit (eps i) (a i) (a (i+1))

def increments (h : ℕ) (eps l : ℕ → ℕ) : ℕ → ℕ
  | 0 => quotient h l 0
  | i+1 => quotient h l (i+1) -
      (quotient h l i+forced eps (residue h l) (i+1))

def accum (eps a g : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ range (i+1), (g j+forced eps a j)

lemma accum_zero (eps a g : ℕ → ℕ) :
    accum eps a g 0 = g 0 := by simp [accum, forced]

lemma accum_succ (eps a g : ℕ → ℕ) (i : ℕ) :
    accum eps a g (i+1) =
      accum eps a g i+g (i+1)+forced eps a (i+1) := by
  unfold accum
  rw [sum_range_succ]
  omega

def encode (h : ℕ) (eps a g : ℕ → ℕ) (i : ℕ) : ℕ :=
  radix h i*accum eps a g i+a i

theorem encode_carry (h : ℕ) (eps a g : ℕ → ℕ)
    (he : ∀ i < h, eps i ≤ 1) (ha : DigitsOK h a) :
    CarryOK h eps (encode h eps a g) := by
  intro i hi
  have ha' : a i < 2*radix h (i+1) := by
    rw [← radix_step h i hi]
    exact ha i hi.le
  have hb := ha (i+1) (by omega)
  unfold encode
  rw [radix_step h i hi]
  apply (carry_iff _ _ _ _ _ _ (he i hi) ha' hb).2
  rw [accum_succ, forced]
  omega

/-- The quotient/residue decoding of the encoded vector is exact. -/
theorem decode_encode (h : ℕ) (eps a g : ℕ → ℕ)
    (ha : DigitsOK h a) (i : ℕ) (hi : i ≤ h) :
    quotient h (encode h eps a g) i = accum eps a g i ∧
      residue h (encode h eps a g) i = a i := by
  apply radix_unique (radix h i) _ _ _ _
    (residue_lt h (encode h eps a g) i) (ha i hi)
  exact (decompose h (encode h eps a g) i).symm

theorem decode_increments (h : ℕ) (eps a g : ℕ → ℕ)
    (ha : DigitsOK h a) (i : ℕ) (hi : i ≤ h) :
    increments h eps (encode h eps a g) i = g i := by
  cases i with
  | zero =>
    simpa only [increments, accum_zero] using
      (decode_encode h eps a g ha 0 hi).1
  | succ i =>
    have h0 := decode_encode h eps a g ha i (by omega)
    have h1 := decode_encode h eps a g ha (i+1) hi
    simp only [increments, forced, h0.1, h0.2, h1.1, h1.2, accum_succ]
    omega

/-- Every admissible lag vector is reconstructed from its unique
residue digits and nonnegative increments, at all represented indices. -/
theorem encode_decode (h : ℕ) (eps l : ℕ → ℕ)
    (he : ∀ i < h, eps i ≤ 1) (hc : CarryOK h eps l)
    (i : ℕ) (hi : i ≤ h) :
    encode h eps (residue h l) (increments h eps l) i = l i := by
  have hacc : ∀ j ≤ h,
      accum eps (residue h l) (increments h eps l) j = quotient h l j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [accum_zero, increments]
    | succ j ih =>
      intro hj
      have hj' : j < h := by omega
      have hprev := ih hj'.le
      have hq := (lag_carry_iff h eps l j hj' (he j hj')).1 (hc j hj')
      simp only [accum_succ, hprev, increments, forced]
      omega
  unfold encode
  rw [hacc i hi]
  exact (decompose h l i).symm

noncomputable section

/-- The independent-increment ratio is the product of the radix powers
of all later ratios. The residue law uses precisely the forced carries. -/
def suffixRatio (h : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ (range (h+1)).filter (fun i => j ≤ i), r i ^ radix h i

def residueWeight (h : ℕ) (r : ℕ → ℝ) (eps a : ℕ → ℕ) : ℝ :=
  (∏ i ∈ range (h+1), r i ^ a i) *
    (∏ j ∈ range (h+1), suffixRatio h r j ^ forced eps a j)

def incrementWeight (h : ℕ) (r : ℕ → ℝ) (g : ℕ → ℕ) : ℝ :=
  ∏ j ∈ range (h+1), suffixRatio h r j ^ g j

lemma pow_sum_range (b : ℝ) (u : ℕ → ℕ) (n : ℕ) :
    b^(∑ i ∈ range n, u i) = ∏ i ∈ range n, b^(u i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, prod_range_succ, pow_add, ih]

lemma prod_pow_local (s : Finset ℕ) (b : ℕ → ℝ) (k : ℕ) :
    (∏ i ∈ s, b i)^k = ∏ i ∈ s, (b i)^k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, mul_pow, ih]

lemma filtered_prefix (n i : ℕ) (hi : i < n) :
    (range n).filter (fun j => j ≤ i) = range (i+1) := by
  ext j
  simp only [mem_filter, mem_range]
  omega

/-- Reorder the triangular array of radix increments, without any
division, limit, sign or independence premise. -/
theorem triangular_prod (n : ℕ) (b : ℕ → ℝ) (u : ℕ → ℕ) :
    (∏ i ∈ range n, b i ^ (∑ j ∈ range (i+1), u j)) =
      ∏ j ∈ range n, (∏ i ∈ (range n).filter (fun i => j ≤ i), b i)^u j := by
  calc
    _ = ∏ i ∈ range n, ∏ j ∈ range n, if j ≤ i then b i ^ u j else 1 := by
      apply prod_congr rfl
      intro i hi
      rw [pow_sum_range, ← filtered_prefix n i (mem_range.mp hi), Finset.prod_filter]
    _ = ∏ j ∈ range n, ∏ i ∈ range n, if j ≤ i then b i ^ u j else 1 := by
      exact Finset.prod_comm
    _ = _ := by
      apply prod_congr rfl
      intro j _
      rw [← Finset.prod_filter, prod_pow_local]

/-- Pointwise exact positive factorization of the actual carry density. -/
theorem encoded_weight (h : ℕ) (r : ℕ → ℝ) (eps a g : ℕ → ℕ) :
    (∏ i ∈ range (h+1), r i ^ encode h eps a g i) =
      residueWeight h r eps a * incrementWeight h r g := by
  have he : (∏ i ∈ range (h+1), r i ^ encode h eps a g i) =
      (∏ i ∈ range (h+1), r i ^ a i) *
        (∏ i ∈ range (h+1), (r i ^ radix h i)^accum eps a g i) := by
    rw [← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [encode, pow_add, pow_mul, mul_comm]
  rw [he]
  unfold accum
  rw [triangular_prod]
  unfold residueWeight incrementWeight suffixRatio
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

def suffixScore (h : ℕ) (B : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ (range (h+1)).filter (fun i => j ≤ i), B i * (radix h i : ℝ)

def residueScore (h : ℕ) (B : ℕ → ℝ) (eps a : ℕ → ℕ) : ℝ :=
  (∑ i ∈ range (h+1), B i * (a i : ℝ)) +
    (∑ j ∈ range (h+1), suffixScore h B j * (forced eps a j : ℝ))

def incrementScore (h : ℕ) (B : ℕ → ℝ) (g : ℕ → ℕ) : ℝ :=
  ∑ j ∈ range (h+1), suffixScore h B j * (g j : ℝ)

theorem triangular_sum (n : ℕ) (b u : ℕ → ℝ) :
    (∑ i ∈ range n, b i*(∑ j ∈ range (i+1), u j)) =
      ∑ j ∈ range n, (∑ i ∈ (range n).filter (fun i => j ≤ i), b i)*u j := by
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range n, if j ≤ i then b i*u j else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, ← filtered_prefix n i (mem_range.mp hi), Finset.sum_filter]
    _ = ∑ j ∈ range n, ∑ i ∈ range n, if j ≤ i then b i*u j else 0 := by
      exact Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, Finset.sum_mul]

/-- Every additive lag score splits into a residue score and an
independent-increment score with exactly the suffix coefficients. -/
theorem encoded_score (h : ℕ) (B : ℕ → ℝ) (eps a g : ℕ → ℕ) :
    (∑ i ∈ range (h+1), B i*(encode h eps a g i : ℝ)) =
      residueScore h B eps a + incrementScore h B g := by
  have he : (∑ i ∈ range (h+1), B i*(encode h eps a g i : ℝ)) =
      (∑ i ∈ range (h+1), B i*(a i : ℝ)) +
        (∑ i ∈ range (h+1), (B i*(radix h i : ℝ))*(accum eps a g i : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [encode, Nat.cast_add, Nat.cast_mul]
    ring
  rw [he]
  have hc (i : ℕ) : (accum eps a g i : ℝ) =
      ∑ j ∈ range (i+1), ((g j : ℝ)+(forced eps a j : ℝ)) := by
    simp only [accum, Nat.cast_sum, Nat.cast_add]
  simp_rw [hc]
  rw [triangular_sum]
  unfold residueScore incrementScore suffixScore
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-! Finite rectangle and finite residue-DP moment soundness. -/

def moments {α : Type*} (s : Finset α) (u X : α → ℝ) : ℝ × ℝ × ℝ :=
  (∑ a ∈ s, u a, ∑ a ∈ s, u a*X a, ∑ a ∈ s, u a*(X a)^2)

def combine (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1*q.1, p.2.1*q.1+p.1*q.2.1,
    p.2.2*q.1+2*p.2.1*q.2.1+p.1*q.2.2)

def rectMoments {α β : Type*} (s : Finset α) (t : Finset β)
    (w X : α → β → ℝ) : ℝ × ℝ × ℝ :=
  (∑ a ∈ s, ∑ b ∈ t, w a b,
    ∑ a ∈ s, ∑ b ∈ t, w a b*X a b,
    ∑ a ∈ s, ∑ b ∈ t, w a b*(X a b)^2)

lemma rect_mass {α β : Type*} (s : Finset α) (t : Finset β)
    (u : α → ℝ) (v : β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, u a*v b) =
      (∑ a ∈ s, u a)*(∑ b ∈ t, v b) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem rect_first {α β : Type*} (s : Finset α) (t : Finset β)
    (u X : α → ℝ) (v Y : β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, u a*v b*(X a+Y b)) =
      (∑ a ∈ s, u a*X a)*(∑ b ∈ t, v b) +
        (∑ a ∈ s, u a)*(∑ b ∈ t, v b*Y b) := by
  have he (a : α) (b : β) : u a*v b*(X a+Y b) =
      (u a*X a)*v b + u a*(v b*Y b) := by ring
  simp_rw [he, Finset.sum_add_distrib]
  rw [rect_mass s t (fun a => u a*X a) v,
    rect_mass s t u (fun b => v b*Y b)]

theorem rect_second {α β : Type*} (s : Finset α) (t : Finset β)
    (u X : α → ℝ) (v Y : β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, u a*v b*(X a+Y b)^2) =
      (∑ a ∈ s, u a*(X a)^2)*(∑ b ∈ t, v b) +
        2*(∑ a ∈ s, u a*X a)*(∑ b ∈ t, v b*Y b) +
        (∑ a ∈ s, u a)*(∑ b ∈ t, v b*(Y b)^2) := by
  have he (a : α) (b : β) : u a*v b*(X a+Y b)^2 =
      (u a*(X a)^2)*v b + (2*(u a*X a))*(v b*Y b) +
        u a*(v b*(Y b)^2) := by ring
  simp_rw [he, Finset.sum_add_distrib]
  rw [rect_mass s t (fun a => u a*(X a)^2) v,
    rect_mass s t (fun a => 2*(u a*X a)) (fun b => v b*Y b),
    rect_mass s t u (fun b => v b*(Y b)^2), ← Finset.mul_sum]

theorem rect_moments {α β : Type*} (s : Finset α) (t : Finset β)
    (u X : α → ℝ) (v Y : β → ℝ) :
    rectMoments s t (fun a b => u a*v b) (fun a b => X a+Y b) =
      combine (moments s u X) (moments t v Y) := by
  unfold rectMoments combine moments
  rw [rect_mass s t u v, rect_first s t u X v Y, rect_second s t u X v Y]

/-- Exact finite moment factorization of the encoded carry law, with
any finite residue set and any finite increment rectangle. -/
theorem carry_rectangle_moments {α β : Type*} (s : Finset α) (t : Finset β)
    (h : ℕ) (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (a : α → ℕ → ℕ) (g : β → ℕ → ℕ) :
    rectMoments s t
      (fun x y => ∏ i ∈ range (h+1), r i^encode h eps (a x) (g y) i)
      (fun x y => ∑ i ∈ range (h+1), B i*(encode h eps (a x) (g y) i : ℝ)) =
      combine (moments s (fun x => residueWeight h r eps (a x))
        (fun x => residueScore h B eps (a x)))
        (moments t (fun y => incrementWeight h r (g y))
          (fun y => incrementScore h B (g y))) := by
  simp_rw [encoded_weight, encoded_score]
  exact rect_moments s t _ _ _ _

def shiftMoments (c w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w*p.1, w*(p.2.1+c*p.1), w*(p.2.2+2*c*p.2.1+c^2*p.1))

def addMoments (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1+q.1, p.2.1+q.2.1, p.2.2+q.2.2)

theorem moments_shift {α : Type*} (s : Finset α) (u X : α → ℝ) (c w : ℝ) :
    moments s (fun a => w*u a) (fun a => X a+c) =
      shiftMoments c w (moments s u X) := by
  have h1 (a : α) : w*u a*(X a+c) =
      w*(u a*X a+c*u a) := by ring
  have h2 (a : α) : w*u a*(X a+c)^2 =
      w*(u a*(X a)^2+2*c*(u a*X a)+c^2*u a) := by ring
  unfold moments shiftMoments
  simp_rw [h1, h2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma sum_split {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (f g : α → ℝ) :
    (∑ a ∈ s, if p a then f a else g a) =
      (∑ a ∈ s.filter p, f a)+(∑ a ∈ s.filter (fun a => ¬ p a), g a) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : p a <;> simp [ha]

theorem moments_split {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (u v X Y : α → ℝ) :
    moments s (fun a => if p a then u a else v a)
      (fun a => if p a then X a else Y a) =
      addMoments (moments (s.filter p) u X)
        (moments (s.filter (fun a => ¬ p a)) v Y) := by
  have h1 (a : α) : (if p a then u a else v a)*(if p a then X a else Y a) =
      if p a then u a*X a else v a*Y a := by
    by_cases h : p a <;> simp [h]
  have h2 (a : α) : (if p a then u a else v a)*(if p a then X a else Y a)^2 =
      if p a then u a*(X a)^2 else v a*(Y a)^2 := by
    by_cases h : p a <;> simp [h]
  unfold moments addMoments
  simp_rw [h1, h2, sum_split]

/-- One exact positive residue-DP update. The previous digit range
splits at 2*b+eps. Each branch uses its actual weight and score shift;
prefix and suffix moment sums can be accumulated independently. -/
theorem residue_step (s : Finset ℕ) (u X : ℕ → ℝ) (b eps : ℕ)
    (c C w P : ℝ) :
    moments s (fun a => if a ≤ 2*b+eps then w*u a else (w*P)*u a)
      (fun a => if a ≤ 2*b+eps then X a+c else X a+(c+C)) =
      addMoments
        (shiftMoments c w (moments (s.filter (fun a => a ≤ 2*b+eps)) u X))
        (shiftMoments (c+C) (w*P)
          (moments (s.filter (fun a => ¬ a ≤ 2*b+eps)) u X)) := by
  rw [moments_split, moments_shift, moments_shift]

end

#print axioms carry_iff
#print axioms encode_decode
#print axioms decode_increments
#print axioms encoded_weight
#print axioms encoded_score
#print axioms carry_rectangle_moments
#print axioms residue_step

end Swarm.BBFM7.PositiveCarryResidue
