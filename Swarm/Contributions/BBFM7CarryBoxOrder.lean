import Swarm.Contributions.BBFM7CarryBoxClosure

/-! Exact finite reordering between the forward conditional recursion
and the backwards fixed-last-coordinate recurrence. This is the remaining
enumeration seam for #461's finite comparison. The box convention here is
0 <= lag < K (the #461 inclusive cap k corresponds to K=k+1). -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.CarryBoxOrder
open Swarm.BBFM7.CarryBoxTransport

noncomputable section

def shift {α : Type*} (f : ℕ → α) : ℕ → α := fun i => f (i+1)

def carry (eps j : ℕ) : ℕ := (j+1-eps)/2

lemma carry_iff (eps j l : ℕ) (_he : eps ≤ 1) :
    carry eps j ≤ l ↔ j ≤ 2*l+eps := by
  unfold carry
  omega

def gate (r : ℝ) (lo j : ℕ) : ℝ := if lo ≤ j then r^j else 0

/-- First-coordinate recursion, with d+1 coordinates and a lower
bound on the first lag. -/
def forward (K : ℕ) (F : ℝ → ℝ) :
    ℕ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℕ) → ℕ → ℝ → ℝ
  | 0,r,B,_,lo,x => ∑ j ∈ range K,gate (r 0) lo j*F (x+B 0*(j:ℝ))
  | d+1,r,B,eps,lo,x =>
    ∑ j ∈ range K,gate (r 0) lo j*
      forward K F d (shift r) (shift B) (shift eps)
        (carry (eps 0) j) (x+B 0*(j:ℝ))

/-- Backwards recursion with fixed last lag, using the common finite
range for every inner sum. The lower bound is on the first lag only. -/
def reverse (K : ℕ) (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (F : ℝ → ℝ) (lo : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0,l,x => gate (r 0) lo l*F (x+B 0*(l:ℝ))
  | d+1,l,x => (r (d+1))^l *
      ∑ j ∈ range K, if j ≤ 2*l+eps d then
        reverse K r B eps F lo d j (x+B (d+1)*(l:ℝ)) else 0

/-- Separate the first coordinate while keeping the last fixed. Only
finite Fubini and the exact parity-aware carry equivalence are used. -/
theorem reverse_first (K : ℕ) (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (F : ℝ → ℝ) (lo : ℕ) (he : eps 0 ≤ 1) (d l : ℕ) (x : ℝ) :
    reverse K r B eps F lo (d+1) l x =
      ∑ j ∈ range K,gate (r 0) lo j*
        reverse K (shift r) (shift B) (shift eps) F
          (carry (eps 0) j) d l (x+B 0*(j:ℝ)) := by
  induction d generalizing l x with
  | zero =>
    rw [reverse,mul_sum]
    apply sum_congr rfl
    intro j _
    have hc := carry_iff (eps 0) j l he
    have hx : x+B 1*(l:ℝ)+B 0*(j:ℝ)=
        x+B 0*(j:ℝ)+B 1*(l:ℝ) := by ring
    simp only [reverse,shift,Nat.zero_add]
    rw [hx]
    by_cases hj : j ≤ 2*l+eps 0
    · rw [ite_eq_left hj]
      simp only [gate,ite_eq_left (hc.mpr hj)]
      ring
    · rw [ite_eq_right hj,mul_zero]
      have hnc : ¬carry (eps 0) j ≤ l := fun h => hj (hc.mp h)
      simp only [gate,ite_eq_right hnc,zero_mul,mul_zero]
  | succ d ih =>
    rw [reverse]
    let G : ℕ → ℕ → ℝ := fun i j =>
      gate (r 0) lo i *
        (if j ≤ 2*l+eps (d+1) then
          reverse K (shift r) (shift B) (shift eps) F
            (carry (eps 0) i) d j
            (x+B (d+2)*(l:ℝ)+B 0*(i:ℝ)) else 0)
    calc
      _ = (r (d+2))^l*(∑ j ∈ range K,∑ i ∈ range K,G i j) := by
        congr 1
        apply sum_congr rfl
        intro j _
        by_cases hj : j ≤ 2*l+eps (d+1)
        · rw [ite_eq_left hj,ih]
          simp only [G,ite_eq_left hj]
        · simp only [G,ite_eq_right hj,mul_zero,sum_const_zero]
      _ = ∑ i ∈ range K,gate (r 0) lo i*
          reverse K (shift r) (shift B) (shift eps) F
            (carry (eps 0) i) (d+1) l (x+B 0*(i:ℝ)) := by
        rw [sum_comm,mul_sum]
        apply sum_congr rfl
        intro i _
        rw [reverse]
        simp only [G,shift]
        rw [← mul_sum]
        have hx : x+B (d+2)*(l:ℝ)+B 0*(i:ℝ) =
            x+B 0*(i:ℝ)+B (d+2)*(l:ℝ) := by ring
        simp only [hx]
        ring

theorem forward_reverse (K : ℕ) (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (F : ℝ → ℝ) (lo : ℕ) (he : ∀ i, eps i ≤ 1) (d : ℕ) (x : ℝ) :
    forward K F d r B eps lo x =
      ∑ l ∈ range K,reverse K r B eps F lo d l x := by
  induction d generalizing r B eps lo x with
  | zero => rfl
  | succ d ih =>
    rw [forward]
    have hs : ∀ i, shift eps i ≤ 1 := fun i => he (i+1)
    simp_rw [ih (shift r) (shift B) (shift eps) _ hs]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    exact (reverse_first K r B eps F lo (he 0) d l x).symm

lemma sum_guard_of_support (K N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j, K ≤ j → f j=0) :
    (∑ j ∈ range K,if j<N then f j else 0) = ∑ j ∈ range N,f j := by
  by_cases h : K ≤ N
  · calc
      _ = ∑ j ∈ range K,f j := by
        apply sum_congr rfl
        intro j hj
        exact ite_eq_left (lt_of_lt_of_le (mem_range.mp hj) h)
      _ = _ := sum_subset (range_mono h) (fun j _ hj =>
        hf j (by have hh : ¬j<K := fun hlt => hj (mem_range.mpr hlt); omega))
  · have hh : N ≤ K := le_of_lt (lt_of_not_ge h)
    symm
    calc
      _ = ∑ j ∈ range N,if j<N then f j else 0 := by
        apply sum_congr rfl
        intro j hj
        exact (ite_eq_left (mem_range.mp hj)).symm
      _ = _ := sum_subset (range_mono hh) (fun j _ hj => by
        have hn : ¬j<N := fun hlt => hj (mem_range.mpr hlt)
        exact ite_eq_right hn)

lemma box_zero (K : ℕ) (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (F : ℝ → ℝ) (d l : ℕ) (x : ℝ) (hl : K ≤ l) :
    boxPay r B eps F K d l x=0 := by
  cases d <;> simp [boxPay,not_lt_of_ge hl]

theorem reverse_box (K : ℕ) (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (F : ℝ → ℝ) (d l : ℕ) (x : ℝ) (hl : l<K) :
    reverse K r B eps F 0 d l x=boxPay r B eps F K d l x := by
  induction d generalizing l x with
  | zero => simp [reverse,boxPay,gate,hl]
  | succ d ih =>
    rw [reverse,boxPay,ite_eq_left hl]
    congr 1
    calc
      _ = ∑ j ∈ range K,if j<2*l+eps d+1 then
          boxPay r B eps F K d j (x+B (d+1)*(l:ℝ)) else 0 := by
        apply sum_congr rfl
        intro j hj
        by_cases hjc : j ≤ 2*l+eps d
        · have hlt : j < 2*l+eps d+1 := by omega
          rw [ite_eq_left hjc,ite_eq_left hlt]
          exact ih j _ (mem_range.mp hj)
        · have hnlt : ¬j < 2*l+eps d+1 := by omega
          rw [ite_eq_right hjc,ite_eq_right hnlt]
      _ = _ := sum_guard_of_support K (2*l+eps d+1) _
        (fun j hj => box_zero K r B eps F d j _ hj)

/-- Exact order-independent common-box sum, for every payoff. In
particular, the normalization and signed square in the forward
comparison are the same objects as those in CarryBoxClosure. -/
theorem forward_box (K : ℕ) (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (F : ℝ → ℝ) (he : ∀ i, eps i ≤ 1) (d : ℕ) (x : ℝ) :
    forward K F d r B eps 0 x =
      ∑ l ∈ range K,boxPay r B eps F K d l x := by
  rw [forward_reverse K r B eps F 0 he]
  apply sum_congr rfl
  intro l hl
  exact reverse_box K r B eps F d l x (mem_range.mp hl)

open Swarm.BBFM7.FiniteGeometricSquare
open Swarm.BBFM7.CarryTopCapMoments
open Swarm.BBFM7.CarryBoxClosure

/-- The comparison-facing endpoint. Its finite-box premise uses the
forward enumeration and the conclusion contains no cutoff witness or
asserted moment. The source-law comparison itself is a separate input. -/
theorem exact_forward_comparison (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (he : ∀ i, eps i ≤ 1)
    (d m : ℕ) (S A : ℝ)
    (hcompare : ∀ K : ℕ, m ≤ K →
      A ≤ forward K (fun y => y^2) d r B eps 0 (-S)/
        forward K (fun _ => 1) d r B eps 0 0) :
    A ≤ closedTotal (squareTerms (expansion r B eps d) S)/
      closedTotal (expansion r B eps d).mass := by
  apply exact_box_comparison r B eps hr he d m S A
  intro K hK
  simpa only [forward_box K r B eps _ he d] using hcompare K hK

end

#print axioms reverse_first
#print axioms forward_box
#print axioms exact_forward_comparison

end Swarm.BBFM7.CarryBoxOrder
