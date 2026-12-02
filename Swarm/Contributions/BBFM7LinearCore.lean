import BBFM.Binary.Blocks
import BBFM.Binary.BlockMonotonicity
import BBFM.Binary.CentralSlope

open Polynomial Finset BinaryShape BinaryResearch

namespace Swarm.BBFM7.LinearBand
noncomputable section

-- The following elementary shape/alignment helpers are adapted from the
-- independent candidate in PR #56, so this module does not depend on that
-- unmerged branch.
lemma tail_center (m j : ℕ) (hj : j ≤ m) :
    center (2*j) + (∑ i ∈ Ico j m, (jumpLength i-1)) = center (2*m) := by
  induction m, hj using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm]
    have h := center_step m
    have hq := jumpLength_pos m
    rw [show 2*(m+1)=2*m+2 by omega]
    omega

lemma jump_uniform (i : ℕ) :
    (1+X : ℤ[X])*jump i = uniform (2*jumpLength i) := by
  rw [jump_geometric]
  have h : (∑ r ∈ range (jumpLength i), (X : ℤ[X])^(2*r)) =
      (uniform (jumpLength i)).comp (X^2) := by
    simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]
  rw [h,uniform_double]

lemma odd_geom_shape (P : ℤ[X]) (c q : ℕ) (hq : 1 ≤ q)
    (hP : HasShape P (2*c+1)) :
    HasShape (P*evenGeometric q) (2*(c+q-1)+1) := by
  let D := 2*(c+q-1)+1
  have hcoeff (k : ℕ) : (P*evenGeometric q).coeff k =
      ∑ i ∈ range q, intCoeff P ((k : ℤ)-2*i) := by
    rw [← intCoeff_nat, intCoeff_mul_evenGeometric]
  constructor
  · intro k hk
    rw [hcoeff]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    have hz : 0 ≤ (k : ℤ)-2*i := by omega
    rw [intCoeff, ite_eq_left hz, hP.support _ (by omega)]
  · intro k hk
    change k ≤ D at hk
    change (P*evenGeometric q).coeff k = (P*evenGeometric q).coeff (D-k)
    rw [hcoeff,hcoeff]
    calc
      _ = ∑ i ∈ range q, intCoeff P ((k : ℤ)-2*((q-1-i : ℕ):ℤ)) := by
        exact (sum_range_reflect (fun i : ℕ => intCoeff P ((k : ℤ)-2*i)) q).symm
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have he : ((D-k : ℕ):ℤ)-2*i =
            ((2*c+1 : ℕ):ℤ)-((k : ℤ)-2*((q-1-i : ℕ):ℤ)) := by dsimp [D]; omega
        rw [he,intCoeff_reflection P _ hP.support hP.symm]
  · intro k
    rw [hcoeff]
    exact sum_nonneg fun i _ => intCoeff_nonneg P hP.nonneg _
  · intro k hk
    exact polynomial_odd_geometric_lower_mono P c q
      hP.support hP.symm hP.nonneg hP.mono k (by omega)

lemma odd_jump_product_shape (P : ℤ[X]) (c : ℕ) (hP : HasShape P (2*c+1))
    (I : Finset ℕ) :
    HasShape (P*∏ i ∈ I, jump i) (2*(c+∑ i ∈ I, (jumpLength i-1))+1) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hP
  | @insert i I hi ih =>
    let Q := P*∏ r ∈ I, jump r
    have hq := jumpLength_pos i
    have hh := odd_geom_shape Q (c+∑ r ∈ I, (jumpLength r-1))
      (jumpLength i) (by omega) ih
    have hj : evenGeometric (jumpLength i)=jump i := by
      rw [jump_geometric,evenGeometric]
    rw [hj] at hh
    have he : P*∏ r ∈ insert i I, jump r = Q*jump i := by
      rw [prod_insert hi]
      dsimp [Q]
      ring
    rw [he,sum_insert hi]
    convert hh using 1
    omega


/-- A cone of nonnegative, centered interval convolutions. The degree
    parameter includes zero padding. Addition does not change the center. -/
inductive Wide (L d : ℕ) : ℤ[X] → Prop
  | zero : Wide L d 0
  | term (l q : ℕ) (Q : ℤ[X]) (hl : L ≤ l) (hp : 0 < l)
      (hd : q + l = d + 1) (hs : HasShape Q q) :
      Wide L d (uniform l * Q)
  | add {P Q : ℤ[X]} : Wide L d P → Wide L d Q → Wide L d (P + Q)

theorem wide_sum {ι : Type*} (L d : ℕ) (I : Finset ι) (P : ι → ℤ[X])
    (h : ∀ i ∈ I, Wide L d (P i)) : Wide L d (∑ i ∈ I, P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Wide.zero (L := L) (d := d))
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact Wide.add (h i (mem_insert_self i I))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- A long interval factor forces concavity throughout its centered band,
    irrespective of the total degree or the shape of the other summands. -/
theorem wide_curvature {L d : ℕ} {P : ℤ[X]} (h : Wide L d P) (z : ℤ)
    (hlo : (d : ℤ) - L ≤ 2*z) (hhi : 2*z ≤ (d : ℤ) + L) :
    0 ≤ curvature P z := by
  induction h with
  | zero => simp [curvature, intCoeff]
  | term l q Q hl hp hd hs =>
    exact uniform_central_concavity Q q l hs z (by omega) (by omega)
  | add hP hQ ihP ihQ =>
    rw [curvature_add]
    exact add_nonneg ihP ihQ

/-- Reserve just ONE binomial factor in a dyadic refinement. The long
    interval doubles in length; the remaining odd-degree shape survives
    every sparse jump, regardless of the jump lengths. -/
theorem wide_lift {L d : ℕ} {P : ℤ[X]} (h : Wide L d P)
    (j : ℕ) (hj : 1 ≤ j) (I : Finset ℕ) :
    Wide (2*L) (2*d+2*j+2*(∑ i ∈ I, (jumpLength i-1)))
      ((∏ i ∈ I, jump i) * (1+X)^(2*j) * P.comp (X^2)) := by
  induction h with
  | zero => simpa using
      (Wide.zero (L := 2*L) (d := 2*d+2*j+2*(∑ i ∈ I, (jumpLength i-1))))
  | term l q Q hl hp hd hs =>
    let R := ((1+X)^(2*j-1) * Q.comp (X^2)) * ∏ i ∈ I, jump i
    have hs1 := binomial_comp_square_shape Q q (2*j-1) (by omega) hs
    rw [show 2*q+(2*j-1)=2*(q+j-1)+1 by omega] at hs1
    have hs2 := odd_jump_product_shape _ _ hs1 I
    have he : (∏ i ∈ I, jump i) * (1+X)^(2*j) *
        (uniform l * Q).comp (X^2) = uniform (2*l)*R := by
      rw [show 2*j=(2*j-1)+1 by omega, pow_succ, mul_comp]
      dsimp [R]
      rw [← uniform_double]
      ring
    rw [he]
    exact Wide.term (2*l) (2*(q+j-1+∑ i ∈ I, (jumpLength i-1))+1) R
      (by omega) (by omega) (by omega) hs2
  | add hP hQ ihP ihQ =>
    rw [add_comp, mul_add]
    exact Wide.add ihP ihQ

lemma source_shape_positive_index (n : ℕ) (hn : 1 ≤ n) :
    HasShape (numB n) (2*center n) := by
  by_cases h : 2 ≤ n
  · exact numB_shape n h
  · have he : n=1 := by omega
    subst n
    have hp : numB 1 = 1 := by simpa [numB_zero] using (numB_odd 0)
    have hc : center 1 = 0 := by
      have he := center_odd 0
      rw [he]
      simp [center]
    rw [hp,hc,mul_zero]
    constructor
    · intro k hk
      simp [coeff_one, show k ≠ 0 by omega]
    · intro k hk
      have he : k=0 := by omega
      subst k
      rfl
    · intro k
      by_cases hk : k=0 <;> simp [coeff_one,hk]
    · intro k hk
      omega

def liftBlock (m j : ℕ) (Q : ℤ[X]) : ℤ[X] :=
  tailFactor m j * (1+X)^(2*j) * Q.comp (X^2)

lemma liftBlock_add (m j : ℕ) (P Q : ℤ[X]) :
    liftBlock m j (P+Q) = liftBlock m j P + liftBlock m j Q := by
  simp only [liftBlock, add_comp, mul_add]

/-- A low nonzero block has a long jump available. Pair that jump with a
    single binomial factor and retain odd shape in all remaining factors. -/
theorem wide_low_block (L m j a : ℕ) (hj : 1 ≤ j) (ha : a ∈ Ico j m)
    (hL : L ≤ 2*jumpLength a) :
    Wide L (2*center (2*m)) (sourceBlock m j) := by
  classical
  have hjm : j ≤ m := by have := mem_Ico.mp ha; omega
  let I := (Ico j m).erase a
  let Q := ((1+X)^(2*j-1) * (numB j).comp (X^2)) * ∏ i ∈ I, jump i
  have hq := jumpLength_pos a
  have hs := binomial_comp_square_shape (numB j) (2*center j) (2*j-1)
    (by omega) (source_shape_positive_index j hj)
  rw [show 2*(2*center j)+(2*j-1)=2*(2*center j+j-1)+1 by omega] at hs
  have hs' := odd_jump_product_shape _ _ hs I
  have hprod : tailFactor m j = (∏ i ∈ I, jump i)*jump a := by
    unfold tailFactor I
    exact (prod_erase_mul _ _ ha).symm
  have hsum := sum_erase_add (Ico j m) (fun i => jumpLength i-1) ha
  have hc := tail_center m j hjm
  have hcd := center_double j
  have he : sourceBlock m j = uniform (2*jumpLength a)*Q := by
    rw [sourceBlock,hprod,show 2*j=(2*j-1)+1 by omega,pow_succ, ← jump_uniform]
    dsimp [Q]
    ring
  rw [he]
  refine Wide.term (2*jumpLength a)
    (2*(2*center j+j-1+∑ i ∈ I, (jumpLength i-1))+1) Q hL (by omega) ?_ hs'
  dsimp [I] at *
  omega

lemma jump_at_power (h : ℕ) : 2^(h+1) ≤ jumpLength (2^h-1) := by
  have hp : 0 < (2:ℕ)^h := by positivity
  have he : 2^h-1+1=(2:ℕ)^h := by omega
  have hd : 2^h ∣ (2^h-1)+1 := by rw [he]
  have hv := (padicValNat_dvd_iff_le_of_ne_one (p:=2) (n:=h)
    (by decide) (by omega : (2^h-1)+1 ≠ 0)).mp hd
  unfold jumpLength
  exact pow_le_pow_right₀ (by decide) (by omega)

/-- All recursively unrolled nonzero paths, stopped when a long jump is
    available or the target interval has shrunk to length one. -/
def widePart : ℕ → ℕ → ℤ[X]
  | 0, n => numB n
  | h+1, n => ∑ j ∈ range (n/2+1),
      if j=0 then 0 else if j<2^h then sourceBlock (n/2) j
      else liftBlock (n/2) j (widePart h j)

/-- The omitted paths are exactly those hitting the zero block before
    stopping. This is a positive polynomial, not a signed estimate. -/
def zeroPath : ℕ → ℕ → ℤ[X]
  | 0, _ => 0
  | h+1, n => ∑ j ∈ range (n/2+1),
      if j=0 then sourceBlock (n/2) j else if j<2^h then 0
      else liftBlock (n/2) j (zeroPath h j)

theorem exact_split (h n : ℕ) : numB n = widePart h n + zeroPath h n := by
  induction h generalizing n with
  | zero => simp [widePart, zeroPath]
  | succ h ih =>
    conv_lhs => rw [numB_even_part n, numB_unrolled]
    simp only [widePart, zeroPath, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    by_cases hz : j=0
    · simp [hz]
    · by_cases hl : j<2^h
      · simp [hz,hl]
      · simp only [ite_eq_right hz,ite_eq_right hl,← liftBlock_add,← ih j]
        rfl

/-- The core has a uniform factor of length at least 2^h in every term.
    Its entire linear-width central band is unconditionally concave. -/
theorem widePart_wide (h n : ℕ) (hn : 2^h ≤ n) :
    Wide (2^h) (2*center n) (widePart h n) := by
  induction h generalizing n with
  | zero =>
    have hs := source_shape_positive_index n (by simpa using hn)
    have hw := Wide.term (L := 1) (d := 2*center n) 1 (2*center n) (numB n)
      (by decide) (by decide) (by omega) hs
    simpa [widePart,uniform] using hw
  | succ h ih =>
    rw [widePart]
    apply wide_sum
    intro j hj
    have hjm : j ≤ n/2 := by have := mem_range.mp hj; omega
    have hp : 0 < (2:ℕ)^h := by positivity
    have hm : 2^h ≤ n/2 := by rw [pow_succ] at hn; omega
    have hcenter := center_even_part n
    by_cases hz : j=0
    · simp only [ite_eq_left hz]
      exact Wide.zero
    · by_cases hl : j<2^h
      · simp only [ite_eq_right hz, ite_eq_left hl]
        rw [hcenter]
        have ha : 2^h-1 ∈ Ico j (n/2) := mem_Ico.mpr ⟨by omega,by omega⟩
        exact wide_low_block (2^(h+1)) (n/2) j (2^h-1) (by omega) ha
          (by have := jump_at_power h; omega)
      · simp only [ite_eq_right hz,ite_eq_right hl]
        have hh := wide_lift (ih j (by omega)) j (by omega) (Ico j (n/2))
        have hsum := tail_center (n/2) j hjm
        have hc := center_double j
        have he : 2*(2*center j)+2*j+2*(∑ i ∈ Ico j (n/2), (jumpLength i-1)) =
            2*center n := by omega
        rw [he] at hh
        simpa [pow_succ', liftBlock, tailFactor] using hh

theorem linear_core_curvature (h n : ℕ) (s : ℤ) (hn : 2^h ≤ n)
    (hs : -(2^h : ℤ) ≤ 2*s) (hs' : 2*s ≤ (2^h : ℤ)) :
    0 ≤ curvature (widePart h n) ((center n : ℤ)+s) := by
  apply wide_curvature (widePart_wide h n hn) <;> push_cast <;> omega

/-- Exact reduction to the zero-path curvature budget in a band whose
    width is a fixed fraction of n when 2^h is the greatest dyadic scale. -/
theorem source_curvature_ge_zeroPath (h n : ℕ) (s : ℤ) (hn : 2^h ≤ n)
    (hs : -(2^h : ℤ) ≤ 2*s) (hs' : 2*s ≤ (2^h : ℤ)) :
    curvature (zeroPath h n) ((center n : ℤ)+s) ≤
      curvature (numB n) ((center n : ℤ)+s) := by
  have hc := linear_core_curvature h n s hn hs hs'
  rw [exact_split h n, curvature_add]
  omega

end
end Swarm.BBFM7.LinearBand
