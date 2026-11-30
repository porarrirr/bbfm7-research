import Swarm.Contributions.BBFM7StrongCentralChord
import Swarm.Contributions.BBFM7MassNormalization
import Swarm.Contributions.BBFM7GeometricSecondResidual
import Swarm.Contributions.BBFM7GeometricPower

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.CentralChord Swarm.BBFM7.StrongCentralChord Swarm.BBFM7.StrongChordLayer
open Swarm.BBFM7.MassNormalization Swarm.BBFM7.GeometricSecond

namespace Swarm.BBFM7.LinearResidualChord
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def quotientBlock (m j q : ℕ) : ℤ[X] :=
  tailFactor m j * (1+X)^(2*j-q) * (numB j).comp (X^2)

lemma quotientBlock_mul (m j : ℕ) (hj : 1≤j) :
    (1+X)*quotientBlock m j 1=sourceBlock m j := by
  unfold quotientBlock sourceBlock
  have hpow : (1+X : ℤ[X])^(2*j) = (1+X)^(2*j-1)*(1+X) := by
    nth_rewrite 1 [show 2*j = 2*j-1+1 by omega]
    rw [pow_succ]
  rw [hpow]
  ring

lemma quotientBlock_step (m j : ℕ) (hj : 1≤j) :
    (1+X)*quotientBlock m j 2=quotientBlock m j 1 := by
  unfold quotientBlock
  rw [show 2*j-1=2*j-2+1 by omega,pow_succ]
  ring

def upperQuotient (m j q : ℕ) : ℤ[X] :=
  ∑ i ∈ Ico (j+1) (m+1), quotientBlock m i q

def prefixError (m j : ℕ) : ℤ[X] := residual (2*m)-upperQuotient m j 1

def prefixError2 (m j : ℕ) : ℤ[X] := secondResidual (2*m)-upperQuotient m j 2

lemma split_blocks (m j l : ℕ) (hj : j ≤ l) :
    (∑ i ∈ range (l+1), sourceBlock m i) =
      (∑ i ∈ range (j+1), sourceBlock m i) +
        ∑ i ∈ Ico (j+1) (l+1), sourceBlock m i := by
  exact (sum_range_add_sum_Ico (sourceBlock m)
    (show j+1≤l+1 by omega)).symm


lemma prefixError_mul (m j : ℕ) (hj : j≤m) :
    (1+X)*prefixError m j=prefixNumerator m j-
      C ((-1:ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m) := by
  unfold prefixError
  rw [mul_sub,residual_identity,upperQuotient,mul_sum]
  have he : (∑ i ∈ Ico (j+1) (m+1), (1+X)*quotientBlock m i 1) =
      ∑ i ∈ Ico (j+1) (m+1), sourceBlock m i := by
    apply sum_congr rfl
    intro i hi
    exact quotientBlock_mul m i (by have hh := mem_Ico.mp hi; omega)
  rw [he,numB_unrolled,split_blocks m j m hj,←prefixNumerator_eq_blocks m j hj]
  ring

lemma prefixError2_mul (m j : ℕ) (hm : 0<center (2*m)) :
    (1+X)*prefixError2 m j=prefixError m j := by
  unfold prefixError2 prefixError
  rw [mul_sub,secondResidual_identity _ hm,upperQuotient,mul_sum,upperQuotient]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact quotientBlock_step m i (by have hh := mem_Ico.mp hi; omega)

lemma prefix_nonneg (m j k : ℕ) : 0 ≤ (prefixNumerator m j).coeff k :=
  coeff_mul_nonneg _ _ (tailFactor_nonneg m j) (numB_nonneg (2*j)) k

lemma partial_mass_le_eval (P : ℤ[X]) (hn : ∀ k : ℕ, 0 ≤ P.coeff k) (k : ℕ) :
    (∑ i ∈ range (k+1), P.coeff i) ≤ P.eval 1 := by
  have he : P.eval 1 = ∑ i ∈ range (P.natDegree+1), P.coeff i := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  rw [he]
  by_cases hk : k ≤ P.natDegree
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by
      intro i hi _
      exact hn i)
  · have hs : (∑ i ∈ range (P.natDegree+1), P.coeff i) =
        ∑ i ∈ range (k+1), P.coeff i := by
      apply sum_subset (range_mono (by omega))
      intro i hi hnmem
      apply coeff_eq_zero_of_natDegree_lt
      simp only [mem_range] at hnmem
      omega
    rw [hs]

lemma prefixError_coeff_step (m j k : ℕ) (hj : j ≤ m)
    (hk : k < center (2*m)) :
    (prefixError m j).coeff k + intCoeff (prefixError m j) ((k:ℤ)-1) =
      (prefixNumerator m j).coeff k := by
  have he := congrArg (fun P : ℤ[X] => intCoeff P (k:ℤ)) (prefixError_mul m j hj)
  rw [intCoeff_one_add_X_mul, intCoeff_nat, intCoeff_nat, coeff_sub] at he
  have hzero :
      (C ((-1 : ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m) : ℤ[X]).coeff k = 0 := by
    rw [coeff_C_mul, coeff_X_pow]
    have hne : k ≠ center (2*m) := by omega
    simp [hne]
  rw [hzero, sub_zero] at he
  exact he

/-- The low prefix need not be unimodal after division by 1+X.
Its alternating partial sums are nevertheless controlled by its exact mass. -/
lemma prefixError_partial_bound (m j k : ℕ) (hj : j ≤ m)
    (hk : k < center (2*m)) :
    -(∑ i ∈ range (k+1), (prefixNumerator m j).coeff i) ≤
      (prefixError m j).coeff k ∧
      (prefixError m j).coeff k ≤ ∑ i ∈ range (k+1), (prefixNumerator m j).coeff i := by
  induction k with
  | zero =>
    have h := prefixError_coeff_step m j 0 hj hk
    norm_num [intCoeff] at h ⊢
    have hn := prefix_nonneg m j 0
    omega
  | succ k ih =>
    obtain ⟨hlo,hhi⟩ := ih (by omega)
    have h := prefixError_coeff_step m j (k+1) hj hk
    rw [show ((k+1:ℕ):ℤ)-1=(k:ℤ) by omega, intCoeff_nat] at h
    rw [sum_range_succ]
    have hn := prefix_nonneg m j (k+1)
    omega

lemma prefixError_mass_bound (m j k : ℕ) (hj : j ≤ m)
    (hk : k < center (2*m)) :
    -(A m * 5^j) ≤ (prefixError m j).coeff k ∧
      (prefixError m j).coeff k ≤ A m * 5^j := by
  obtain ⟨hl,hh⟩ := prefixError_partial_bound m j k hj hk
  have h := (partial_mass_le_eval (prefixNumerator m j) (prefix_nonneg m j) k).trans
    (prefix_mass_le m j hj)
  constructor <;> omega


lemma prefixError2_coeff_step (m j k : ℕ) (hm : 0<center (2*m)) :
    (prefixError2 m j).coeff k+intCoeff (prefixError2 m j) ((k:ℤ)-1)=
      (prefixError m j).coeff k := by
  have he := congrArg (fun P : ℤ[X] => intCoeff P (k:ℤ)) (prefixError2_mul m j hm)
  rw [intCoeff_one_add_X_mul,intCoeff_nat,intCoeff_nat] at he
  exact he

lemma prefixError2_mass_bound (m j k : ℕ) (hj : j≤m)
    (hk : k<center (2*m)) :
    -(((k:ℤ)+1)*(A m*5^j))≤(prefixError2 m j).coeff k ∧
      (prefixError2 m j).coeff k≤((k:ℤ)+1)*(A m*5^j) := by
  induction k with
  | zero =>
    have he := prefixError2_coeff_step m j 0 (by omega)
    norm_num [intCoeff] at he
    have hb := prefixError_mass_bound m j 0 hj hk
    norm_num
    omega
  | succ k ih =>
    obtain ⟨hl,hh⟩ := ih (by omega)
    have he := prefixError2_coeff_step m j (k+1) (by omega)
    rw [show ((k+1:ℕ):ℤ)-1=(k:ℤ) by omega,intCoeff_nat] at he
    have hb := prefixError_mass_bound m j (k+1) hj hk
    push_cast
    constructor <;> nlinarith only [he,hl,hh,hb.1,hb.2]

lemma prefix_curvature_budget (m j k q : ℕ) (hj : j≤m)
    (hk : 1≤k) (hkc : k+1<center (2*m)) (hq : q=1 ∨ q=2) :
    -(4*((center (2*m):ℤ)+1)*(A m*5^j)) ≤
      curvature (if q=1 then prefixError m j else prefixError2 m j) k := by
  have hmass : 0≤A m*5^j := mul_nonneg (A_pos m).le (by positivity)
  have hb (i : ℕ) (hi : i<center (2*m)) :
      -(((center (2*m):ℤ)+1)*(A m*5^j)) ≤
        (if q=1 then prefixError m j else prefixError2 m j).coeff i ∧
      (if q=1 then prefixError m j else prefixError2 m j).coeff i ≤
        ((center (2*m):ℤ)+1)*(A m*5^j) := by
    rcases hq with rfl|rfl
    · simp only [ite_true]
      have ha := prefixError_mass_bound m j i hj hi
      have hle := mul_le_mul_of_nonneg_right
        (show (1:ℤ)≤(center (2*m):ℤ)+1 by omega) hmass
      constructor <;> nlinarith only [ha.1,ha.2,hle]
    · simp only [show (2:ℕ)≠1 by decide,ite_false]
      have ha := prefixError2_mass_bound m j i hj hi
      have hle := mul_le_mul_of_nonneg_right
        (show (i:ℤ)+1≤(center (2*m):ℤ)+1 by omega) hmass
      constructor <;> linarith only [ha.1,ha.2,hle]
  obtain ⟨h1,h2⟩ := hb (k-1) (by omega)
  obtain ⟨h3,h4⟩ := hb k (by omega)
  obtain ⟨h5,h6⟩ := hb (k+1) hkc
  unfold curvature
  rw [show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega]
  simp only [intCoeff_nat]
  nlinarith only [h2,h3,h6]

lemma curvature_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ[X]) (z : ℤ) :
    curvature (∑ i ∈ S, f i) z = ∑ i ∈ S, curvature (f i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [curvature, intCoeff]
  | @insert i S hi ih =>
    rw [sum_insert hi, curvature_add, ih, sum_insert hi]


lemma upper_quotient_chord (m j q W : ℕ) (hjm : j≤m)
    (hr : m-j+q+2≤2*j)
    (h : Chord (firstDifference (numB j)) (2*(center j:ℤ)+1-W) (2*(center j:ℤ)+1)) :
    Chord (firstDifference (quotientBlock m j q))
      (2*(center (2*m):ℤ)+1-q-2*W) (2*(center (2*m):ℤ)+1-q) := by
  let R := 2*j-q-(m-j)-2
  let Q := (1+X : ℤ[X])^2*(numB j).comp (X^2)
  have hQ := dyadic_twice_chord _ _ _ h
  change Chord (firstDifference Q) _ _ at hQ
  have hB := binomial_chord Q _ _ hQ R
  have hU := chord_uniform_product _ _ _ hB (Ico j m)
  have he : quotientBlock m j q=(∏ r ∈ Ico j m, uniform (2*jumpLength r))*((1+X)^R*Q) := by
    rw [quotientBlock,← filled_tail m j hjm]
    have hp : (1+X : ℤ[X])^(2*j-q)=(1+X)^(m-j)*(1+X)^R*(1+X)^2 := by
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
  have hcj : center (2*j)=j+2*center j := center_double j
  have hd : 4*center j+(R+2)+(∑ r ∈ Ico j m, (2*jumpLength r-1))=2*center (2*m)-q := by
    dsimp [R]
    omega
  have hdz := congrArg (fun x : ℕ => (x:ℤ)) hd
  have hq : q≤2*center (2*m) := by omega
  rw [Nat.cast_sub hq] at hdz
  push_cast at hdz
  convert hU using 1 <;> omega

lemma top_source_strict (m r : ℕ) (hr : 7≤r) (hlo : 2^r≤m)
    (hhi : m<2^(r+1)) :
    StrictCentral (numB m) (center m) (2^r) (ceilThree (2*(m/2))) := by
  have hR : 2^r=2*2^(r-1) := by
    rw [←pow_succ',show r-1+1=r by omega]
  have ht := source_strict_three (m/2) (r-1) (by omega)
    (by omega : 2^(r-1)≤m/2) (by rw [show r-1+1=r by omega]; omega)
  rw [show r-1+1=r by omega,←numB_even_part m,←center_even_part m] at ht
  exact ht

lemma lower_source_chord (m r j : ℕ) (hr : 7≤r) (hlo : 2^r≤m)
    (hhi : m<2^(r+1)) (hj : m/2<j) (hjm : j≤m) :
    Chord (firstDifference (numB j)) (2*(center j:ℤ)+1-2^(r-1)) (2*(center j:ℤ)+1) := by
  have hR : 2^r=2*2^(r-1) := by rw [←pow_succ',show r-1+1=r by omega]
  have hRz : ((2^r:ℕ):ℤ)=2*((2^(r-1):ℕ):ℤ) := by exact_mod_cast hR
  have hW : 2^(r-1)=2*2^(r-2) := by rw [←pow_succ',show r-2+1=r-1 by omega]
  have hH : 2^(r+1)=2*2^r := by rw [pow_succ']
  have hjlo : 2^(r-1)≤j := by omega
  by_cases h : 2^r≤j
  · have hs := top_source_strict j r hr h (by omega)
    have hc := strict_to_chord _ _ _ _ (numB_shape j (by
      have hh : (2:ℕ)^6≤2^(r-1) := pow_le_pow_right₀ (by decide) (by omega)
      norm_num at hh
      omega)) (ceilThree_nonneg _) hs
    intro a b hab ha hb
    have hn : 0 ≤ ((2^(r-1):ℕ):ℤ) := by positivity
    have hle : 2*(center j:ℤ)+1-((2^r:ℕ):ℤ) ≤
        2*(center j:ℤ)+1-((2^(r-1):ℕ):ℤ) := by
      rw [hRz]
      linarith
    exact hc a b hab (hle.trans ha) hb
  · have hs := source_strict_three (j/2) (r-2) (by omega)
      (by omega : 2^(r-2)≤j/2)
      (by rw [show r-2+1=r-1 by omega]; omega)
    rw [show r-2+1=r-1 by omega,←numB_even_part j,←center_even_part j] at hs
    apply strict_to_chord _ _ _ _ _ (ceilThree_nonneg _) hs
    apply numB_shape
    have hh : (2:ℕ)^6≤2^(r-1) := pow_le_pow_right₀ (by decide) (by omega)
    norm_num at hh
    omega

lemma firstDifference_bernoulli (Q : ℤ[X]) (z : ℤ) :
    firstDifference ((1+X)*Q) z=firstDifference Q z+firstDifference Q (z-1) := by
  unfold firstDifference
  rw [intCoeff_one_add_X_mul,intCoeff_one_add_X_mul]
  ring

lemma center_square (m : ℕ) : center (2*m)≤m^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h0 : m=0
    · subst m
      norm_num [center]
    by_cases h1 : m=1
    · subst m
      norm_num [center]
    have hc := center_double m
    rw [center_even_part m] at hc
    have hh := ih (m/2) (by omega)
    have hle : 2*(m/2)≤m := by omega
    have hsq := Nat.mul_le_mul hle hle
    have hm : 2*m≤m*m := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left m (show 2≤m by omega)
    nlinarith only [hc,hh,hsq,hm]

lemma residual_power_budget (m : ℕ) (hm : 128≤m) :
    (4096:ℤ)*(m:ℤ)^4*5^(m/2)≤3^(m-1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m≤129
    · interval_cases m <;> norm_num
    · let t := m-2
      have ht := ih t (by dsimp [t]; omega) (by dsimp [t]; omega)
      have hmT : (m:ℤ)=(t:ℤ)+2 := by dsimp [t]; omega
      have hd : m/2=t/2+1 := by dsimp [t]; omega
      have hp : m-1=(t-1)+2 := by dsimp [t]; omega
      have hlin : 8*(m:ℤ)≤9*(t:ℤ) := by omega
      have hpow := pow_le_pow_left₀ (show 0≤8*(m:ℤ) by positivity) hlin 4
      rw [mul_pow,mul_pow] at hpow
      norm_num at hpow
      have ht4 : 0≤(t:ℤ)^4 := by positivity
      have hpoly : 5*(m:ℤ)^4≤9*(t:ℤ)^4 := by nlinarith only [hpow,ht4]
      have hs := mul_le_mul_of_nonneg_right hpoly (show 0≤(4096:ℤ)*5^(t/2) by positivity)
      have hp9 := mul_le_mul_of_nonneg_left ht (show (0:ℤ)≤9 by norm_num)
      rw [hd,hp,pow_succ (5:ℤ),pow_add]
      norm_num
      nlinarith only [hs,hp9]

/-- The exact top quotient layer pays the alternating prefix bound,
even after two inverse Bernoulli operations. -/
lemma top_quotient_margin (m r u q : ℕ) (hr : 7≤r) (hlo : 2^r≤m)
    (hhi : m<2^(r+1)) (hu : 1≤u) (huW : u<2^(r-1)) (hq : q=1 ∨ q=2) :
    4*((center (2*m):ℤ)+1)*(A m*5^(m/2))≤
      curvature (quotientBlock m m q) ((center (2*m):ℤ)-1-u) := by
  have hm : 128≤m := by
    have hh : (2:ℕ)^7≤2^r := pow_le_pow_right₀ (by decide) hr
    norm_num at hh
    omega
  have hH : 2^r=2*2^(r-1) := by rw [←pow_succ',show r-1+1=r by omega]
  have hHz : ((2^r:ℕ):ℤ)=2*((2^(r-1):ℕ):ℤ) := by exact_mod_cast hH
  have hH2z : ((2*2^r:ℕ):ℤ)=4*((2^(r-1):ℕ):ℤ) := by
    have hnat : 2*2^r = 4*2^(r-1) := by rw [hH]; ring
    exact_mod_cast hnat
  have hHzi : (2:ℤ)^r = 2*(2:ℤ)^(r-1) := by
    nth_rewrite 1 [show r = r-1+1 by omega]
    rw [pow_succ]
    ring
  have huWz : (u:ℤ) < (2:ℤ)^(r-1) := by exact_mod_cast huW
  have hW : 2^r≤2*(m/2) := by omega
  have hc := center_double m
  have hs := top_source_strict m r hr hlo hhi
  let k : ℤ := (center (2*m):ℤ)-1-u
  let W : ℕ := 2^r
  let Q : ℤ[X] := (1+X)^2*(numB m).comp (X^2)
  let L : ℤ := 4*(center m:ℤ)+3-2*W
  let U : ℤ := 4*(center m:ℤ)+3
  let Q' : ℤ[X] := (1+X)^(2-q)*Q
  let t := m-2
  let M : ℤ[X] := (1+X)^(2*t)
  let w := weight M (t-1)
  have hQ : Chord (firstDifference Q) L U := by
    have hh := strict_to_chord _ _ _ _ (numB_shape m (by omega)) (ceilThree_nonneg _) hs
    dsimp [Q,L,U,W]
    convert dyadic_twice_chord _ _ _ hh using 1
    · rw [Nat.cast_pow]
      ring
    · ring
  have hQ' : Chord (firstDifference Q') (L+(2-q:ℕ)) (U+(2-q:ℕ)) :=
    binomial_chord Q L U hQ (2-q)
  have h1 := top_outer_three m W (by omega) hW hs (k+1) (k+2)
    (by omega) (by dsimp [k]; omega) (by dsimp [k,W]; omega)
  have h2 := top_outer_three m W (by omega) hW hs k (k+1)
    (by omega) (by dsimp [k]; omega) (by dsimp [k,W]; omega)
  change ceilThree (2*(m/2))≤firstDifference Q (k+1-m)-
    firstDifference Q (k+2-m+2) at h1
  change ceilThree (2*(m/2))≤firstDifference Q (k-m)-
    firstDifference Q (k+1-m+2) at h2
  let D := firstDifference Q' (k-m+1)-firstDifference Q' (k-m+4)
  have hD : ceilThree (2*(m/2))≤D := by
    rcases hq with rfl|rfl
    · dsimp [D,Q']
      norm_num only [Nat.reduceSub,pow_one]
      rw [firstDifference_bernoulli,firstDifference_bernoulli]
      rw [show k+1-m=k-m+1 by ring,show k+2-m+2=k-m+4 by ring] at h1
      rw [show k+1-m+2=k-m+4-1 by ring] at h2
      rw [show k-m+1-1=k-m by ring]
      have hp := ceilThree_nonneg (2*(m/2))
      omega
    · dsimp [D,Q']
      norm_num only [Nat.reduceSub,pow_zero,one_mul]
      convert h1 using 1
      ring_nf
  have hD16 : (3:ℤ)^(m-1)≤16*D := by
    have hp : (3:ℤ)^(m-1)≤3^(2*(m/2)) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold ceilThree at hD
    omega
  have hM : HasShape M (2*t) := binomial_shape _
  have hw0 : 0≤w := weight_nonneg M (2*t) (t-1) hM (by omega)
  have hmargin := mask_margin M Q' (2*t) (t-1) hM (by dsimp [t]; omega)
    (L+(2-q:ℕ)) (U+(2-q:ℕ)) k (k+1) hQ' (by omega)
    (by dsimp [L,W,k,t]; omega) (by dsimp [U,k,t]; omega)
  have hi1 : k-(↑(t-1):ℤ)-↑(2*t-2*(t-1):ℕ)=k-m+1 := by dsimp [t]; omega
  have hi2 : k+1-(↑(t-1):ℤ)=k-m+4 := by dsimp [t]; omega
  rw [hi1,hi2] at hmargin
  change w*D≤firstDifference (M*Q') k-firstDifference (M*Q') (k+1) at hmargin
  have he : quotientBlock m m q=M*Q' := by
    rw [quotientBlock,tailFactor_self,one_mul]
    dsimp [M,Q',Q,t]
    have hp : 2*m-q=2*(m-2)+(2-q)+2 := by omega
    rw [hp,pow_add,pow_add]
    ring
  have hcurv : w*D≤curvature (quotientBlock m m q) k := by
    rw [he]
    unfold firstDifference at hmargin
    rw [show k+1-1=k by ring] at hmargin
    unfold curvature
    omega
  have hw := even_binomial_weight t (by dsimp [t]; omega)
  change (4:ℤ)^t≤2*((t:ℤ)+1)^2*w at hw
  have hp : 2*((t:ℤ)+1)^2≤2*(m:ℤ)^2 := by
    have hle : (t:ℤ)+1≤m := by dsimp [t]; omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0≤(t:ℤ)+1+m by positivity)]
  have hw' := hw.trans (mul_le_mul_of_nonneg_right hp hw0)
  have hprod := mul_le_mul hD16 hw' (by positivity) (by nlinarith only [hD16,show (0:ℤ)≤3^(m-1) by positivity])
  have hpay := mul_le_mul_of_nonneg_right (residual_power_budget m hm) (show (0:ℤ)≤4^t by positivity)
  have hc32 := mul_le_mul_of_nonneg_left hcurv (show 0≤(32:ℤ)*(m:ℤ)^2 by positivity)
  have hfinal : 128*(m:ℤ)^2*4^t*5^(m/2)≤curvature (quotientBlock m m q) k := by
    apply le_of_mul_le_mul_left _ (show 0<(32:ℤ)*(m:ℤ)^2 by positivity)
    nlinarith only [hprod,hpay,hc32]
  have hcenter := center_square m
  have hcenterZ : (center (2*m):ℤ)+1≤2*(m:ℤ)^2 := by
    have ht : (center (2*m):ℤ)≤(m:ℤ)^2 := by exact_mod_cast hcenter
    nlinarith [show (1:ℤ)≤m by omega]
  have hamp := (amplitude_bounds (2*m)).2
  change A m≤(2:ℤ)^(2*m) at hamp
  have hamp' : A m≤16*4^t := by
    rw [show (2:ℤ)^(2*m)=16*4^t by
      rw [pow_mul,show m=t+2 by dsimp [t]; omega,pow_add]
      norm_num
      ring] at hamp
    exact hamp
  have hbudget := mul_le_mul hcenterZ hamp' (A_pos m).le (by positivity)
  have hbudget' := mul_le_mul_of_nonneg_left hbudget (show 0≤(4:ℤ)*5^(m/2) by positivity)
  exact (show 4*((center (2*m):ℤ)+1)*(A m*5^(m/2))≤128*(m:ℤ)^2*4^t*5^(m/2) by
    nlinarith only [hbudget']).trans hfinal

/-- Both literal Bernoulli quotients have a linear-width central region,
with no global PC or negative-variation premise. -/
theorem quotient_linear_curvature (m r u q : ℕ) (hr : 7≤r) (hlo : 2^r≤m)
    (hhi : m<2^(r+1)) (hu : 1≤u) (huW : u<2^(r-1)) (hq : q=1 ∨ q=2) :
    0≤curvature (if q=1 then residual (2*m) else secondResidual (2*m))
      ((center (2*m):ℤ)-1-u) := by
  have hm : 128≤m := by
    have hh : (2:ℕ)^7≤2^r := pow_le_pow_right₀ (by decide) hr
    norm_num at hh
    omega
  have hR : 2^r=2*2^(r-1) := by rw [←pow_succ',show r-1+1=r by omega]
  have hRz : ((2^r:ℕ):ℤ)=2*((2^(r-1):ℕ):ℤ) := by exact_mod_cast hR
  have hc := center_double m
  let k := center (2*m)-1-u
  have hk : 1≤k := by dsimp [k]; omega
  have hkc : k+1<center (2*m) := by dsimp [k]; omega
  have hz : (k:ℤ)=(center (2*m):ℤ)-1-u := by dsimp [k]; omega
  have hupper : curvature (quotientBlock m m q) ((center (2*m):ℤ)-1-u)≤
      curvature (upperQuotient m (m/2) q) ((center (2*m):ℤ)-1-u) := by
    unfold upperQuotient
    rw [curvature_sum]
    apply Finset.single_le_sum (s := Ico (m / 2 + 1) (m + 1))
      (f := fun j => curvature (quotientBlock m j q) ((center (2*m):ℤ)-1-u))
    · intro j hj
      have hj' := mem_Ico.mp hj
      have hs := lower_source_chord m r j hr hlo hhi (by omega) (by omega)
      have hC := upper_quotient_chord m j q (2^(r-1)) (by omega) (by omega) hs
      exact chord_curvature _ _ _ _ hC (by omega) (by omega)
    · exact mem_Ico.mpr (by omega)
  have htop := top_quotient_margin m r u q hr hlo hhi hu huW hq
  have he := prefix_curvature_budget m (m/2) k q (by omega) hk hkc hq
  rw [hz] at he
  have hsplit : (if q=1 then residual (2*m) else secondResidual (2*m)) =
      (if q=1 then prefixError m (m/2) else prefixError2 m (m/2))+
        upperQuotient m (m/2) q := by
    rcases hq with rfl|rfl <;> simp [prefixError,prefixError2]
  rw [hsplit,curvature_add]
  linarith only [hupper,htop,he]

theorem residual_linear_pc (m r u : ℕ) (p : ℤ) (hp : 1≤p)
    (hr : 7≤r) (hlo : 2^r≤m) (hhi : m<2^(r+1))
    (hu : 1≤u) (huW : u<2^(r-1)) :
    let z : ℤ := (center (2*m):ℤ)-1-u
    PowerConcaveAt p (intCoeff (residual (2*m)) (z-1))
      (intCoeff (residual (2*m)) z) (intCoeff (residual (2*m)) (z+1)) := by
  have hm : 24≤m := by
    have hh : (2:ℕ)^7≤2^r := pow_le_pow_right₀ (by decide) hr
    norm_num at hh
    omega
  have h := quotient_linear_curvature m r u 1 hr hlo hhi hu huW (Or.inl rfl)
  simp only [ite_true] at h
  exact Swarm.BBFM7.GeometricPower.pc_at_of_curvature p _ _ hp
    (strong_even m hm).residualShape.nonneg h

theorem secondResidual_linear_pc (m r u : ℕ) (p : ℤ) (hp : 1≤p)
    (hr : 7≤r) (hlo : 2^r≤m) (hhi : m<2^(r+1))
    (hu : 1≤u) (huW : u<2^(r-1)) :
    let z : ℤ := (center (2*m):ℤ)-1-u
    PowerConcaveAt p (intCoeff (secondResidual (2*m)) (z-1))
      (intCoeff (secondResidual (2*m)) z) (intCoeff (secondResidual (2*m)) (z+1)) := by
  have hm : 5≤m := by
    have hh : (2:ℕ)^7≤2^r := pow_le_pow_right₀ (by decide) hr
    norm_num at hh
    omega
  have h := quotient_linear_curvature m r u 2 hr hlo hhi hu huW (Or.inr rfl)
  simp only [show (2:ℕ)≠1 by decide,ite_false] at h
  exact Swarm.BBFM7.GeometricPower.pc_at_of_curvature p _ _ hp
    (fun k => secondResidual_nonneg m k hm) h

#print axioms quotient_linear_curvature
#print axioms residual_linear_pc
#print axioms secondResidual_linear_pc

end
end Swarm.BBFM7.LinearResidualChord
