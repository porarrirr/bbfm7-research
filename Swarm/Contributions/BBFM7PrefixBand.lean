import BBFM.Binary.PrefixBudget
import BBFM.Binary.GeometricShape

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.PrefixBand
noncomputable section
set_option maxHeartbeats 0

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

lemma prefixCorrection_curvature (m j : ℕ) (hj : j ≤ m) (z : ℤ) :
    -(4*amplitude (2*m)) ≤ curvature (prefixCorrection m j) z := by
  have h1 := (prefixCorrection_bounds m j hj (z-1)).2
  have h2 := (prefixCorrection_bounds m j hj z).1
  have h3 := (prefixCorrection_bounds m j hj (z+1)).2
  unfold curvature
  omega

/-- A long jump anywhere in the tail is sufficient; it need not be the last
jump. The signed correction costs at most four times the alternating mass. -/
theorem prefix_curvature (m j a s : ℕ) (hj : 24 ≤ j) (ha : a ∈ Ico j m)
    (hs : s ≤ jumpLength a) :
    -(4*amplitude (2*m)) ≤
      curvature (prefixNumerator m j) ((center (2*m):ℤ)-s) := by
  classical
  have hmem := mem_Ico.mp ha
  have hjm : j ≤ m := by omega
  have hc : 0 < center (2*j) := by rw [center_double]; omega
  have hq := jumpLength_pos a
  let I := (Ico j m).erase a
  let Q := residual (2*j)*∏ i ∈ I, jump i
  let d := 2*(center (2*j)-1+∑ i ∈ I, (jumpLength i-1))+1
  have hr := (strong_even j hj).residualShape
  rw [show 2*center (2*j)-1=2*(center (2*j)-1)+1 by omega] at hr
  have hQ : HasShape Q d := odd_jump_product_shape _ _ hr I
  have hsum := sum_erase_add (Ico j m) (fun i => jumpLength i-1) ha
  have halign := tail_center m j hjm
  have hd : d+2*jumpLength a=2*center (2*m)+1 := by
    dsimp [d,I]
    omega
  have hprod : tailFactor m j = (∏ i ∈ I, jump i)*jump a := by
    unfold tailFactor I
    exact (prod_erase_mul _ _ ha).symm
  have he : prefixNumerator m j =
      uniform (2*jumpLength a)*Q+prefixCorrection m j := by
    unfold prefixNumerator prefixCorrection Q
    rw [numB_reconstruction (2*j),hprod,← jump_uniform]
    ring
  have hcore := uniform_central_concavity Q d (2*jumpLength a) hQ
    ((center (2*m):ℤ)-s) (by omega) (by omega)
  have hC := prefixCorrection_curvature m j hjm ((center (2*m):ℤ)-s)
  rw [he,curvature_add]
  omega

lemma pow_two_interval (s : ℕ) (hs : 1 ≤ s) :
    ∃ a : ℕ, s ≤ 2^a ∧ 2^a < 2*s := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨0,by norm_num,by norm_num⟩
  | succ s hs ih =>
    obtain ⟨a,ha,hb⟩ := ih
    by_cases h : s+1 ≤ 2^a
    · exact ⟨a,h,by omega⟩
    · have he : 2^a=s := by omega
      refine ⟨a+1,?_,?_⟩
      · rw [pow_succ,he]
        omega
      · rw [pow_succ,he]
        omega

theorem exists_long_jump (m j s : ℕ) (hs : 1 ≤ s) (hjm : j+2*s ≤ m) :
    ∃ a ∈ Ico j m, s ≤ jumpLength a := by
  obtain ⟨r,hr1,hr2⟩ := pow_two_interval s hs
  let p : ℕ := 2^r
  have hp : 0 < p := by dsimp [p]; positivity
  let h := p*(j/p+1)
  have hdiv := Nat.div_add_mod j p
  have hm := Nat.mod_lt j hp
  have he : h+j%p=j+p := by
    dsimp [h]
    rw [Nat.mul_add,mul_one]
    omega
  have hjh : j<h := by omega
  have hhm : h≤m := by dsimp [p] at he; omega
  let a := h-1
  have hah : a+1=h := by dsimp [a]; omega
  have hd : 2^r ∣ a+1 := by rw [hah]; exact ⟨j/p+1,rfl⟩
  have hv := (padicValNat_dvd_iff_le_of_ne_one (p:=2) (n:=r)
    (by decide) (by omega : a+1 ≠ 0)).mp hd
  refine ⟨a,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  unfold jumpLength
  exact hr1.trans (pow_le_pow_right₀ (by decide) (by omega))

end
end Swarm.BBFM7.PrefixBand
