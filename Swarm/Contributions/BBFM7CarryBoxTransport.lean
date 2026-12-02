import Swarm.Contributions.BBFM7CarryTopCapMoments

/-! From an arbitrary common finite comparison box to the closed directed
carry moments. The top-cap comparison uses the exact carry inequality:
if the last lag is l, every earlier lag at distance i is < 2^i*(l+1).
This avoids a limit, a differentiation theorem, or an infinite expectation. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.CarryBoxTransport
open Swarm.BBFM7.FiniteGeometricSquare
open Swarm.BBFM7.CarryTopCapMoments

noncomputable section

/-- Sum over the exact predecessor carry constraints with the last lag fixed.
The incoming shift x is added to the complete additive lag score. -/
def freePay (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ) :
    ℕ → ℕ → ℝ → ℝ
  | 0,l,x => (r 0)^l*F (x+B 0*(l:ℝ))
  | d+1,l,x =>
    (r (d+1))^l * ∑ j ∈ range (2*l+eps d+1),
      freePay r B eps F d j (x+B (d+1)*(l:ℝ))

/-- Exactly the same law in the common box 0<=lag<K at every coordinate. -/
def boxPay (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ) (K : ℕ) :
    ℕ → ℕ → ℝ → ℝ
  | 0,l,x => if l<K then (r 0)^l*F (x+B 0*(l:ℝ)) else 0
  | d+1,l,x =>
    if l<K then (r (d+1))^l * ∑ j ∈ range (2*l+eps d+1),
      boxPay r B eps F K d j (x+B (d+1)*(l:ℝ)) else 0

theorem free_nonneg (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hF : ∀ x, 0 ≤ F x) (d l : ℕ) (x : ℝ) :
    0 ≤ freePay r B eps F d l x := by
  induction d generalizing l x with
  | zero => exact mul_nonneg (pow_nonneg (hr 0) _) (hF _)
  | succ d ih =>
    rw [freePay]
    exact mul_nonneg (pow_nonneg (hr (d+1)) _) (sum_nonneg (fun j _ => ih j _))

theorem box_nonneg (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hF : ∀ x, 0 ≤ F x) (K d l : ℕ) (x : ℝ) :
    0 ≤ boxPay r B eps F K d l x := by
  induction d generalizing l x with
  | zero =>
    rw [boxPay]
    split
    · exact mul_nonneg (pow_nonneg (hr 0) _) (hF _)
    · exact le_rfl
  | succ d ih =>
    rw [boxPay]
    split
    · exact mul_nonneg (pow_nonneg (hr (d+1)) _) (sum_nonneg (fun j _ => ih j _))
    · exact le_rfl

theorem box_le_free (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hF : ∀ x, 0 ≤ F x) (K d l : ℕ) (x : ℝ) :
    boxPay r B eps F K d l x ≤ freePay r B eps F d l x := by
  induction d generalizing l x with
  | zero =>
    rw [boxPay,freePay]
    split
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (hr 0) _) (hF _)
  | succ d ih =>
    rw [boxPay,freePay]
    split
    · exact mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => ih j _))
        (pow_nonneg (hr (d+1)) _)
    · exact mul_nonneg (pow_nonneg (hr (d+1)) _)
        (sum_nonneg (fun j _ => free_nonneg r B eps F hr hF d j _))

/-- When the entire predecessor cone fits in the common box, removing the
cap changes literally nothing, even for arbitrary signed payoffs. -/
theorem box_eq_free (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ)
    (heps : ∀ i, eps i ≤ 1) (K d l : ℕ) (x : ℝ)
    (hK : 2^d*(l+1) ≤ K) :
    boxPay r B eps F K d l x = freePay r B eps F d l x := by
  induction d generalizing l x with
  | zero =>
    have hl : l<K := by simp only [pow_zero,one_mul] at hK; omega
    simp only [boxPay,freePay,ite_eq_left hl]
  | succ d ih =>
    have hp : 1 ≤ (2:ℕ)^(d+1) := by
      have h : 0 < (2:ℕ)^(d+1) := by positivity
      omega
    have hh : l+1 ≤ 2^(d+1)*(l+1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (l+1) hp
    have hl : l<K := by omega
    rw [boxPay,freePay,ite_eq_left hl]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have h' : j+1 ≤ 2*(l+1) := by have := heps d; omega
    have h'' : 2^d*(j+1) ≤ K := by
      calc
        _ ≤ 2^d*(2*(l+1)) := Nat.mul_le_mul_left _ h'
        _ = 2^(d+1)*(l+1) := by rw [pow_succ,mul_assoc]
        _ ≤ K := hK
    exact ih j _ h''

/-- A top cap n fits in the common box K as soon as 2^d*n<=K.
No truncation error from earlier carry coordinates is discarded. -/
theorem top_lower_box (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hF : ∀ x, 0 ≤ F x)
    (heps : ∀ i, eps i ≤ 1) (d n K : ℕ) (x : ℝ)
    (hK : 2^d*n ≤ K) :
    (∑ l ∈ range n,freePay r B eps F d l x) ≤
      ∑ l ∈ range K,boxPay r B eps F K d l x := by
  have hp : 1 ≤ (2:ℕ)^d := by
    have h : 0 < (2:ℕ)^d := by positivity
    omega
  have hn : n ≤ K :=
    (by simpa only [one_mul] using Nat.mul_le_mul_right n hp : n ≤ 2^d*n).trans hK
  calc
    _ = ∑ l ∈ range n,boxPay r B eps F K d l x := by
      apply sum_congr rfl
      intro l hl
      have h : l+1≤n := by have := mem_range.mp hl; omega
      exact (box_eq_free r B eps F heps K d l x
        ((Nat.mul_le_mul_left _ h).trans hK)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun l _ _ => box_nonneg r B eps F hr hF K d l x)

theorem box_upper_top (r B : ℕ → ℝ) (eps : ℕ → ℕ) (F : ℝ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hF : ∀ x, 0 ≤ F x) (d K : ℕ) (x : ℝ) :
    (∑ l ∈ range K,boxPay r B eps F K d l x) ≤
      ∑ l ∈ range K,freePay r B eps F d l x :=
  sum_le_sum (fun l _ => box_le_free r B eps F hr hF K d l x)

theorem free_mass (r B : ℕ → ℝ) (eps : ℕ → ℕ) (d l : ℕ) (x : ℝ) :
    freePay r B eps (fun _ => 1) d l x = (raw r B eps d l).z := by
  induction d generalizing l x with
  | zero => simp [freePay,raw]
  | succ d ih => simp only [freePay,raw,ih]

/-- Exact evaluation of an arbitrary signed shift of the square. -/
theorem free_square (r B : ℕ → ℝ) (eps : ℕ → ℕ) (d l : ℕ) (x : ℝ) :
    freePay r B eps (fun y => y^2) d l x =
      (raw r B eps d l).v+2*x*(raw r B eps d l).u+x^2*(raw r B eps d l).z := by
  induction d generalizing l x with
  | zero =>
    simp only [freePay,raw]
    ring
  | succ d ih =>
    simp only [freePay,ih,raw]
    simp only [sum_add_distrib,← mul_sum]
    ring

/-- Main transport result: for every common box K at least 2^d*n0,
the same finite directed closed expressions control the normalized
carry-constrained shifted square. This is uniform in the box size.
The numerator and denominator are from exactly the same box law. -/
theorem normalized_box_square_le (r B : ℕ → ℝ) (eps : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (heps : ∀ i, eps i ≤ 1)
    (d n0 K : ℕ) (hK : 2^d*n0 ≤ K) (S : ℝ)
    (hpos : 0 < closedTotal (expansion r B eps d).mass-
      errorAt n0 (expansion r B eps d).mass)
    (hnum : 0 ≤ closedTotal (squareTerms (expansion r B eps d) S)+
      errorAt n0 (squareTerms (expansion r B eps d) S)) :
    (∑ l ∈ range K,boxPay r B eps (fun y => y^2) K d l (-S))/
      (∑ l ∈ range K,boxPay r B eps (fun _ => 1) K d l 0) ≤
      (closedTotal (squareTerms (expansion r B eps d) S)+
        errorAt n0 (squareTerms (expansion r B eps d) S))/
      (closedTotal (expansion r B eps d).mass-
        errorAt n0 (expansion r B eps d).mass) := by
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).1
  have hp : 1 ≤ (2:ℕ)^d := by
    have h : 0 < (2:ℕ)^d := by positivity
    omega
  have hn : n0 ≤ K :=
    (by simpa only [one_mul] using Nat.mul_le_mul_right n0 hp : n0 ≤ 2^d*n0).trans hK
  have hl := top_lower_box r B eps (fun _ => 1) hr0 (fun _ => zero_le_one)
    heps d n0 K 0 hK
  simp only [free_mass] at hl
  have hu := box_upper_top r B eps (fun y => y^2) hr0 sq_nonneg d K (-S)
  have hsq (l : ℕ) : freePay r B eps (fun y => y^2) d l (-S) =
      (raw r B eps d l).v-2*S*(raw r B eps d l).u+S^2*(raw r B eps d l).z := by
    rw [free_square]
    ring
  simp only [hsq] at hu
  have hz := (all_caps_error r B eps hr d n0 n0 le_rfl).1
  have hs := signed_square_error r B eps hr d n0 K hn S
  let L := closedTotal (expansion r B eps d).mass-
    errorAt n0 (expansion r B eps d).mass
  let U := closedTotal (squareTerms (expansion r B eps d) S)+
    errorAt n0 (squareTerms (expansion r B eps d) S)
  let Z := ∑ l ∈ range K,boxPay r B eps (fun _ => 1) K d l 0
  let P := ∑ l ∈ range K,boxPay r B eps (fun y => y^2) K d l (-S)
  have hL : L ≤ Z := by
    have h := (abs_le.mp hz).1
    dsimp [L,Z]
    linarith only [hl,h]
  have hU : P ≤ U := by
    have h := (abs_le.mp hs).2
    dsimp [P,U]
    linarith only [hu,h]
  have hZ : 0 < Z := hpos.trans_le hL
  change P/Z ≤ U/L
  apply (div_le_div_iff₀ hZ hpos).2
  exact (mul_le_mul_of_nonneg_right hU hpos.le).trans
    (mul_le_mul_of_nonneg_left hL hnum)

end

#print axioms box_eq_free
#print axioms top_lower_box
#print axioms free_square
#print axioms normalized_box_square_le

end Swarm.BBFM7.CarryBoxTransport
