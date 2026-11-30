import Swarm.Contributions.BBFM7CentralChordBases
import BBFM.Binary.PrefixBudget
import BBFM.Binary.GeometricShape

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralChord
noncomputable section
set_option maxHeartbeats 0

/- Prefix setup adapted from PR #56 (BBFM7PrefixBand), kept local until
that independent earlier contribution is integrated. The new result
compares arbitrary pairs of first differences, not adjacent curvature. -/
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

def prefixCorrection (m j : ℕ) : ℤ[X] :=
  tailFactor m j * (C ((-1 : ℤ)^center (2*j)*amplitude (2*j))*X^center (2*j))

lemma prefixCorrection_bounds (m j : ℕ) (hj : j ≤ m) :
    ∀ z : ℤ, -amplitude (2*m) ≤ intCoeff (prefixCorrection m j) z ∧
      intCoeff (prefixCorrection m j) z ≤ amplitude (2*m) := by
  induction m, hj using Nat.le_induction with
  | base =>
    intro z
    have ha := (amplitude_bounds (2*j)).1.le
    rw [prefixCorrection,tailFactor_self,one_mul]
    unfold intCoeff
    split_ifs with hz
    · rw [coeff_C_mul,coeff_X_pow]
      split_ifs
      · rw [mul_one]
        rcases neg_one_pow_eq_or ℤ (center (2*j)) with he | he <;> rw [he] <;>
          constructor <;> nlinarith
      · simp only [mul_zero]
        omega
    · omega
  | succ m hm ih =>
    intro z
    have hstep : prefixCorrection (m+1) j =
        prefixCorrection m j * evenGeometric (jumpLength m) := by
      rw [prefixCorrection,prefixCorrection,tailFactor_top_step m j hm,
        jump_geometric,evenGeometric]
      ring
    rw [hstep,intCoeff_mul_evenGeometric,show 2*(m+1)=2*m+2 by omega,amplitude_even]
    have hlo : (∑ _i ∈ range (jumpLength m), -amplitude (2*m)) ≤ 
        ∑ i ∈ range (jumpLength m), intCoeff (prefixCorrection m j) (z-2*i) :=
      sum_le_sum fun i _ => (ih (z-2*i)).1
    have hhi : (∑ i ∈ range (jumpLength m), intCoeff (prefixCorrection m j) (z-2*i)) ≤ 
        ∑ _i ∈ range (jumpLength m), amplitude (2*m) :=
      sum_le_sum fun i _ => (ih (z-2*i)).2
    simp only [sum_const,card_range,nsmul_eq_mul] at hlo hhi
    constructor
    · linarith only [hlo]
    · exact hhi


lemma prefix_chord_margin (m j a W : ℕ) (hj : 24 ≤ j) (ha : a∈Ico j m)
    (hW : W ≤ 2*jumpLength a) (i k : ℤ) (hik : i ≤ k)
    (hlo : 2*(center (2*m):ℤ)+1-W ≤ i+k)
    (hhi : i+k ≤ 2*(center (2*m):ℤ)+1) :
    -(4*amplitude (2*m)) ≤ 
      firstDifference (prefixNumerator m j) i-
        firstDifference (prefixNumerator m j) k := by
  classical
  have hmem := mem_Ico.mp ha
  have hjm : j ≤ m := by omega
  have hc : 0<center (2*j) := by rw [center_double]; omega
  have hq := jumpLength_pos a
  let I := (Ico j m).erase a
  let Q := residual (2*j)*∏ r ∈ I, jump r
  let d := 2*(center (2*j)-1+∑ r ∈ I, (jumpLength r-1))+1
  have hr := (strong_even j hj).residualShape
  rw [show 2*center (2*j)-1=2*(center (2*j)-1)+1 by omega] at hr
  have hQ : HasShape Q d := odd_jump_product_shape _ _ hr I
  have hsum := sum_erase_add (Ico j m) (fun r => jumpLength r-1) ha
  have halign := tail_center m j hjm
  have hd : d+2*jumpLength a=2*center (2*m)+1 := by
    dsimp [d,I]
    omega
  have hprod : tailFactor m j=(∏ r ∈ I, jump r)*jump a := by
    unfold tailFactor I
    exact (prod_erase_mul _ _ ha).symm
  have he : prefixNumerator m j=uniform (2*jumpLength a)*Q+prefixCorrection m j := by
    unfold prefixNumerator prefixCorrection Q
    rw [numB_reconstruction (2*j),hprod,← jump_uniform]
    ring
  have hcore := uniform_seed Q d (2*jumpLength a) hQ i k hik (by omega) (by omega)
  have h1 := (prefixCorrection_bounds m j hjm i).1
  have h2 := (prefixCorrection_bounds m j hjm (i-1)).2
  have h3 := (prefixCorrection_bounds m j hjm k).2
  have h4 := (prefixCorrection_bounds m j hjm (k-1)).1
  have hC : -(4*amplitude (2*m)) ≤ 
      firstDifference (prefixCorrection m j) i-firstDifference (prefixCorrection m j) k := by
    unfold firstDifference
    omega
  rw [he,firstDifference_add,firstDifference_add]
  omega

lemma chord_uniform_product (P : ℤ[X]) (lo hi : ℤ)
    (h : Chord (firstDifference P) lo hi) (I : Finset ℕ) :
    Chord (firstDifference ((∏ r ∈ I, uniform (2*jumpLength r))*P))
      (lo+(∑ r ∈ I, (2*jumpLength r-1):ℕ))
      (hi+(∑ r ∈ I, (2*jumpLength r-1):ℕ)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using h
  | @insert r I hr ih =>
    have hq := jumpLength_pos r
    have hh := uniform_chord _ _ _ ih (2*jumpLength r-1)
    rw [show 2*jumpLength r-1+1=2*jumpLength r by omega] at hh
    rw [prod_insert hr,sum_insert hr,mul_assoc]
    convert hh using 1 <;> push_cast <;> ring

lemma filled_tail (m j : ℕ) (hjm : j ≤ m) :
    (1+X : ℤ[X])^(m-j)*tailFactor m j=∏ r ∈ Ico j m, uniform (2*jumpLength r) := by
  induction m, hjm using Nat.le_induction with
  | base => simp [tailFactor_self]
  | succ m hm ih =>
    rw [tailFactor_top_step m j hm,prod_Ico_succ_top hm,
        show m+1-j=(m-j)+1 by omega,pow_succ,← jump_uniform,← ih]
    ring

lemma uniform_tail_sum (m j : ℕ) :
    (∑ r ∈ Ico j m, (2*jumpLength r-1))=
        2*(∑ r ∈ Ico j m, (jumpLength r-1))+(m-j) := by
  calc
    _ = ∑ r ∈ Ico j m, (2*(jumpLength r-1)+1) := by
      apply sum_congr rfl
      intro r hr
      have := jumpLength_pos r
      omega
    _ = _ := by rw [sum_add_distrib,← mul_sum]; simp

lemma upper_block_chord (m j W : ℕ) (hjm : j ≤ m) (hr : m-j+2 ≤ 2*j)
    (h : Chord (firstDifference (numB j)) (2*(center j:ℤ)+1-W) (2*(center j:ℤ)+1)) :
    Chord (firstDifference (sourceBlock m j))
      (2*(center (2*m):ℤ)+1-2*W) (2*(center (2*m):ℤ)+1) := by
  let R := 2*j-(m-j)-2
  let Q := (1+X : ℤ[X])^2*(numB j).comp (X^2)
  have hQ := dyadic_twice_chord _ _ _ h
  change Chord (firstDifference Q) _ _ at hQ
  have hB := binomial_chord Q _ _ hQ R
  have hU := chord_uniform_product _ _ _ hB (Ico j m)
  have he : sourceBlock m j=(∏ r ∈ Ico j m, uniform (2*jumpLength r))*((1+X)^R*Q) := by
    rw [sourceBlock,← filled_tail m j hjm]
    have hp : (1+X : ℤ[X])^(2*j)=(1+X)^(m-j)*(1+X)^R*(1+X)^2 := by
      rw [←pow_add,←pow_add]
      congr 1
      dsimp [R]
      omega
    rw [hp]
    dsimp [Q]
    ring
  rw [he]
  have hsum := uniform_tail_sum m j
  have hcenter := tail_center m j hjm
  have hcj : center (2*j) = j+2*center j := center_double j
  have hdegree_nat : 4*center j+(R+2)+(∑ r ∈ Ico j m, (2*jumpLength r-1)) =
      2*center (2*m) := by
    dsimp [R]
    omega
  have hdegreez := congrArg (fun x : ℕ => (x : ℤ)) hdegree_nat
  push_cast at hdegreez
  convert hU using 1 <;> omega

end
end Swarm.BBFM7.CentralChord
