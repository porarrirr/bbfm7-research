import Swarm.Contributions.BBFM7PositivePrefix
import BBFM.Binary.UniformProducts

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.LinearBand
noncomputable section

/-- Symmetry with an explicit, possibly padded degree, before proving
    positivity and unimodality. -/
def SymAt (P : ℤ[X]) (d : ℕ) : Prop :=
  P.natDegree ≤ d ∧ P.reflect d = P

lemma symAt_of_shape (P : ℤ[X]) (d : ℕ) (h : HasShape P d) : SymAt P d := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr h.support,?_⟩
  ext k
  rw [coeff_reflect]
  by_cases hk : k ≤ d
  · rw [revAt_le hk]
    exact (h.symm k hk).symm
  · rw [revAt_eq_self_of_lt (by omega)]

lemma symAt_support {P : ℤ[X]} {d : ℕ} (h : SymAt P d) (k : ℕ) (hk : d < k) :
    P.coeff k=0 := coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hk)

lemma symAt_coeff_symm {P : ℤ[X]} {d : ℕ} (h : SymAt P d) (k : ℕ) (hk : k ≤ d) :
    P.coeff k=P.coeff (d-k) := by
  have hh := congrArg (fun Q : ℤ[X] => Q.coeff k) h.2
  rw [coeff_reflect,revAt_le hk] at hh
  exact hh.symm

lemma symAt_mul {P Q : ℤ[X]} {d e : ℕ} (hP : SymAt P d) (hQ : SymAt Q e) :
    SymAt (P*Q) (d+e) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1),?_⟩
  rw [reflect_mul P Q hP.1 hQ.1,hP.2,hQ.2]

lemma symAt_add {P Q : ℤ[X]} {d : ℕ} (hP : SymAt P d) (hQ : SymAt Q d) :
    SymAt (P+Q) d := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hP.1 hQ.1),?_⟩
  rw [reflect_add,hP.2,hQ.2]

lemma symAt_sub {P Q : ℤ[X]} {d : ℕ} (hP : SymAt P d) (hQ : SymAt Q d) :
    SymAt (P-Q) d := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hP.1 hQ.1),?_⟩
  rw [reflect_sub,hP.2,hQ.2]

lemma symAt_centerMonomial (a : ℤ) (r : ℕ) :
    SymAt (C a*X^r) (2*r) := by
  refine ⟨(natDegree_C_mul_X_pow_le _ _).trans (by omega),?_⟩
  rw [reflect_C_mul_X_pow,revAt_le (by omega),show 2*r-r=r by omega]

lemma uniform_shape (l : ℕ) (hl : 0 < l) : HasShape (uniform l) (l-1) := by
  constructor
  · intro k hk
    rw [uniform_coeff,ite_eq_right (by omega : ¬ k<l)]
  · intro k hk
    rw [uniform_coeff,uniform_coeff,ite_eq_left (by omega : k<l),
      ite_eq_left (by omega : l-1-k<l)]
  · intro k
    rw [uniform_coeff]
    split_ifs <;> norm_num
  · intro k hk
    rw [uniform_coeff,uniform_coeff,ite_eq_left (by omega : k<l),
      ite_eq_left (by omega : k+1<l)]

lemma one_shape : HasShape (1:ℤ[X]) 0 := by
  simpa [uniform] using uniform_shape 1 (by decide)

lemma symAt_jump (i : ℕ) : SymAt (jump i) (2*(jumpLength i-1)) := by
  have hq := jumpLength_pos i
  have hdeg := jump_degree i
  have hd : (jump i).natDegree ≤ 2*(jumpLength i-1) := by omega
  have hbern : HasShape (1+X : ℤ[X]) 1 := by
    simpa using one_add_X_mul_shape (1:ℤ[X]) 0 one_shape
  have hs := odd_geom_shape (1+X) 0 (jumpLength i) (by omega) hbern
  have he : evenGeometric (jumpLength i) = jump i := by
    rw [evenGeometric,jump_geometric]
  rw [he] at hs
  have hsym := (symAt_of_shape _ _ hs).2
  have hD : (1+(X:ℤ[X])).natDegree ≤ 1 := by
    rw [add_comm,← C_1,natDegree_X_add_C]
  have hm := reflect_mul (1+X) (jump i) hD hd
  have hdegree : 1+2*(jumpLength i-1)=2*(0+jumpLength i-1)+1 := by omega
  rw [hdegree] at hm
  have hf : (1+(X:ℤ[X])).reflect 1 = 1+X := by
    rw [reflect_add,reflect_one,reflect_one_X]
    simp [add_comm]
  rw [hf,hsym] at hm
  exact ⟨hd,mul_left_cancel₀ one_add_X_ne_zero hm.symm⟩

lemma symAt_jumps (I : Finset ℕ) :
    SymAt (∏ i ∈ I, jump i) (2*(∑ i ∈ I, (jumpLength i-1))) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using symAt_of_shape _ _ one_shape
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h := symAt_mul (symAt_jump i) ih
    convert h using 1
    omega

lemma firstDifference_add' (P Q : ℤ[X]) (z : ℤ) :
    firstDifference (P+Q) z=firstDifference P z+firstDifference Q z := by
  simp only [firstDifference,intCoeff_add]
  ring

lemma firstDifference_sub' (P Q : ℤ[X]) (z : ℤ) :
    firstDifference (P-Q) z=firstDifference P z-firstDifference Q z := by
  simp only [firstDifference,intCoeff_sub]
  ring

lemma intCoeff_C_mul' (A : ℤ) (P : ℤ[X]) (z : ℤ) :
    intCoeff (C A*P) z=A*intCoeff P z := by
  unfold intCoeff
  split_ifs <;> simp

lemma firstDifference_scale' (A : ℤ) (P : ℤ[X]) (z : ℤ) :
    firstDifference (C A*P) z=A*firstDifference P z := by
  simp only [firstDifference,intCoeff_C_mul']
  ring

lemma firstDifference_shift' (P : ℤ[X]) (b : ℕ) (z : ℤ) :
    firstDifference (X^b*P) z=firstDifference P (z-b) := by
  simp only [firstDifference,intCoeff_X_pow_mul]
  rw [show z-1-(b:ℤ)=z-b-1 by ring]

lemma firstDifference_bernoulli (P : ℤ[X]) (z : ℤ) :
    firstDifference ((1+X)*P) z=firstDifference P z+firstDifference P (z-1) := by
  simp only [firstDifference,intCoeff_one_add_X_mul]
  ring

/-- Symmetry plus nonnegative lower first differences implies shape. -/
lemma shape_of_symAt_diffs (P : ℤ[X]) (d : ℕ) (hs : SymAt P d)
    (hm : ∀ k : ℕ, k ≤ d/2 → 0 ≤ firstDifference P k) : HasShape P d := by
  have hlo (k : ℕ) (hk : k ≤ d/2) : 0 ≤ P.coeff k := by
    induction k with
    | zero =>
      simpa [firstDifference,intCoeff] using hm 0 (by omega)
    | succ k ih =>
      have hh := hm (k+1) hk
      rw [firstDifference_nat _ _ (by omega),Nat.add_sub_cancel] at hh
      linarith only [hh,ih (by omega)]
  refine ⟨symAt_support hs,symAt_coeff_symm hs,?_,?_⟩
  · intro k
    by_cases hk : d < k
    · rw [symAt_support hs k hk]
    · by_cases h : k ≤ d/2
      · exact hlo k h
      · rw [symAt_coeff_symm hs k (by omega)]
        exact hlo _ (by omega)
  · intro k hk
    by_cases h : k+1 ≤ d/2
    · have hh := hm (k+1) h
      rw [firstDifference_nat _ _ (by omega),Nat.add_sub_cancel] at hh
      omega
    · have he : d-k=k+1 := by omega
      rw [symAt_coeff_symm hs k (by omega),he]

def jumpMass (I : Finset ℕ) : ℤ := ∏ i ∈ I, (jumpLength i:ℤ)

lemma jumpMass_pos (I : Finset ℕ) : 0 < jumpMass I := by
  unfold jumpMass
  apply prod_pos
  intro i hi
  exact_mod_cast jumpLength_pos i

lemma jump_product_bounds (I : Finset ℕ) (z : ℤ) :
    0 ≤ intCoeff (∏ i ∈ I, jump i) z ∧
      intCoeff (∏ i ∈ I, jump i) z ≤ jumpMass I := by
  classical
  induction I using Finset.induction_on generalizing z with
  | empty =>
    simp only [prod_empty,jumpMass]
    unfold intCoeff
    split_ifs with h
    · rw [coeff_one]
      split_ifs <;> norm_num
    · norm_num
  | @insert i I hi ih =>
    rw [prod_insert hi,mul_comm,jump_geometric,
      ← show evenGeometric (jumpLength i)=
        ∑ r ∈ range (jumpLength i),(X:ℤ[X])^(2*r) by rfl,
      intCoeff_mul_evenGeometric]
    constructor
    · exact sum_nonneg fun j _ => (ih (z-2*j)).1
    · have hh := sum_le_sum (fun j (_ : j ∈ range (jumpLength i)) =>
        (ih (z-2*j)).2)
      simpa only [jumpMass,prod_insert hi,sum_const,card_range,nsmul_eq_mul] using hh

def oddTriangle (r : ℕ) : ℤ[X] := uniform r*uniform (r+1)

lemma oddTriangle_shape (r : ℕ) (hr : 0 < r) : HasShape (oddTriangle r) (2*r-1) := by
  have hz : 0 < (uniform r).coeff 0 := by rw [uniform_coeff,ite_eq_left hr]; norm_num
  have hh := uniform_product_shape (uniform r) (r-1) (r+1) (by omega)
    (uniform_shape r hr) hz
  rw [oddTriangle]
  convert hh using 1
  omega

lemma oddTriangle_strict (r : ℕ) (k : ℤ) (hk0 : 0 ≤ k) (hk : k < r) :
    1 ≤ firstDifference (oddTriangle r) k := by
  rw [oddTriangle,uniform_difference]
  have hkn : k=(k.toNat:ℤ) := by omega
  have h1 : intCoeff (uniform (r+1)) k=1 := by
    rw [hkn,intCoeff_nat,uniform_coeff,ite_eq_left (by omega : k.toNat<r+1)]
  have h0 : intCoeff (uniform (r+1)) (k-r)=0 := by
    rw [intCoeff,ite_eq_right (by omega : ¬ 0≤k-(r:ℤ))]
  rw [h1,h0]
  norm_num

/-- Positive template with a unit alternating evaluation. Its large
    triangular part is designed to survive *every* jump in the tail. -/
def prefixTemplate (r : ℕ) (M eps : ℤ) : ℤ[X] :=
  C M*((1+X)*oddTriangle r)+C eps*X^r

theorem template_tail_shape (r : ℕ) (hr : 0 < r) (I : Finset ℕ)
    (hq : ∀ i ∈ I, jumpLength i ≤ r) (eps : ℤ) (heps : eps=1 ∨ eps= -1) :
    HasShape ((∏ i ∈ I, jump i)*prefixTemplate r (jumpMass I) eps)
      (2*(r+∑ i ∈ I, (jumpLength i-1))) := by
  let T : ℤ[X] := ∏ i ∈ I, jump i
  let Q := oddTriangle r*T
  let R := r+∑ i ∈ I, (jumpLength i-1)
  let M := jumpMass I
  have hR : 0 < R := by dsimp [R]; omega
  have hM : 0 < M := jumpMass_pos I
  have hh := strict_odd_jumps (oddTriangle r) r hr (oddTriangle_shape r hr)
    (oddTriangle_strict r) I hq
  change HasShape Q (2*R-1) ∧
    (∀ k : ℤ, 0 ≤ k → k < R → 1 ≤ firstDifference Q k) at hh
  have hshape := one_add_X_mul_shape Q (2*R-1) hh.1
  rw [show 2*R-1+1=2*R by omega] at hshape
  have hS1 := symAt_of_shape _ _ (scale_shape _ _ M hM.le hshape)
  have hS2 := symAt_mul (symAt_centerMonomial eps r) (symAt_jumps I)
  have hS2' : SymAt (C eps*(X^r*T)) (2*R) := by
    simpa only [R,T,mul_assoc,mul_add] using hS2
  have he : T*prefixTemplate r M eps =
      C M*((1+X)*Q)+C eps*(X^r*T) := by
    dsimp [prefixTemplate,Q]
    ring
  change HasShape (T*prefixTemplate r M eps) (2*R)
  rw [he]
  apply shape_of_symAt_diffs _ _ (symAt_add hS1 hS2')
  intro k hk
  have hkR : k ≤ R := by omega
  have hd1 : 1 ≤ firstDifference ((1+X)*Q) k := by
    rw [firstDifference_bernoulli]
    have h0 := firstDifference_lower_nonneg Q R hR hh.1 (k:ℤ) (by omega)
    have h1 := firstDifference_lower_nonneg Q R hR hh.1 ((k:ℤ)-1) (by omega)
    by_cases hkr : k<R
    · have ht := hh.2 (k:ℤ) (by omega) (by omega)
      omega
    · have ht := hh.2 ((k:ℤ)-1) (by omega) (by omega)
      omega
  have hB0 := jump_product_bounds I ((k:ℤ)-r)
  have hB1 := jump_product_bounds I ((k:ℤ)-r-1)
  change 0 ≤ intCoeff T ((k:ℤ)-r) ∧ intCoeff T ((k:ℤ)-r) ≤ M at hB0
  change 0 ≤ intCoeff T ((k:ℤ)-r-1) ∧ intCoeff T ((k:ℤ)-r-1) ≤ M at hB1
  have hpay := mul_le_mul_of_nonneg_left hd1 hM.le
  rw [mul_one] at hpay
  rw [firstDifference_add',firstDifference_scale',firstDifference_scale',
    firstDifference_shift']
  have hdT : firstDifference T ((k:ℤ)-r) =
      intCoeff T ((k:ℤ)-r) - intCoeff T ((k:ℤ)-r-1) := by
    rw [firstDifference]
  rw [hdT]
  rcases heps with h | h <;> rw [h] <;> nlinarith only [hpay,hB0.1,hB0.2,hB1.1,hB1.2]

/-- Symmetric zero padding preserves shape. -/
lemma shift_shape (P : ℤ[X]) (d b : ℕ) (hs : HasShape P d) :
    HasShape (X^b*P) (d+2*b) := by
  have hmon := symAt_centerMonomial (1:ℤ) b
  have hsym := symAt_mul hmon (symAt_of_shape _ _ hs)
  have hsym' : SymAt (X^b*P) (d+2*b) := by
    simpa only [map_one,one_mul,add_comm] using hsym
  apply shape_of_symAt_diffs _ _ hsym'
  intro k hk
  rw [firstDifference_shift',firstDifference]
  have hh := intCoeff_mono P d hs ((k:ℤ)-b-1) (by omega)
  rw [show (k:ℤ)-b-1+1=k-b by ring] at hh
  omega

end
end Swarm.BBFM7.LinearBand
