import Swarm.Contributions.BBFM7PrefixBand
import Swarm.Contributions.BBFM7BandGeneric
import BBFM.Binary.UniformProducts

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.PrefixBand Swarm.BBFM7.BandGeneric
namespace Swarm.BBFM7.UpperBand
noncomputable section
set_option maxHeartbeats 0

lemma paired_jumps (I : Finset ℕ) :
    ((1+X : ℤ[X])^I.card)*(∏ i ∈ I, jump i) =
      ∏ i ∈ I, uniform (2*jumpLength i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,prod_insert hi,prod_insert hi,pow_succ,← jump_uniform i]
    rw [← ih]
    ring

lemma uniform_products_shape (P : ℤ[X]) (d : ℕ) (hP : HasShape P d)
    (h0 : 0 < P.coeff 0) (I : Finset ℕ) :
    HasShape (P*∏ i ∈ I, uniform (2*jumpLength i))
      (d+∑ i ∈ I, (2*jumpLength i-1)) ∧
    0 < (P*∏ i ∈ I, uniform (2*jumpLength i)).coeff 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using And.intro hP h0
  | @insert i I hi ih =>
    let Q := P*∏ r ∈ I, uniform (2*jumpLength r)
    have hq := jumpLength_pos i
    have hh := uniform_product_shape Q (d+∑ r ∈ I, (2*jumpLength r-1))
      (2*jumpLength i) (by omega) ih.1 ih.2
    have hz : 0 < (Q*uniform (2*jumpLength i)).coeff 0 := by
      rw [mul_coeff_zero,uniform_coeff,ite_eq_left (by omega : 0<2*jumpLength i),mul_one]
      exact ih.2
    have he : P*∏ r ∈ insert i I, uniform (2*jumpLength r) =
        Q*uniform (2*jumpLength i) := by
      rw [prod_insert hi]
      dsimp [Q]
      ring
    rw [he,sum_insert hi]
    refine ⟨?_,hz⟩
    convert hh using 1
    omega

lemma degree_sum (I : Finset ℕ) :
    (∑ i ∈ I, (2*jumpLength i-1)) =
      2*(∑ i ∈ I, (jumpLength i-1))+I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,ih]
    have hq := jumpLength_pos i
    omega

lemma linear_offset (m s : ℕ) (hs : 1 ≤ s) (h : 16*s^2 ≤ m) : 16*s ≤ m := by
  have hh : s ≤ s^2 := by
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right s hs
  exact (Nat.mul_le_mul_left 16 hh).trans h

/-- Upper unrolled blocks have a reserved even binomial mask independent
of the lengths of the jumps. -/
theorem upper_block_band (m r s : ℕ) (hm : 64 ≤ m) (hrlo : m/2 < r)
    (hrhi : r ≤ m) (hs : 1 ≤ s) (hT : 16*s^2 ≤ m) :
    0 ≤ curvature (sourceBlock m r) ((center (2*m):ℤ)-s) := by
  let t := m/8
  let u := 2*r-(m-r)-2*t
  let I := Ico r m
  have hcard : I.card=m-r := by simp [I,Nat.card_Ico]
  have hu : 1 ≤ u := by dsimp [u,t]; omega
  have hsum : 2*t+u+I.card=2*r := by dsimp [u,t]; omega
  let P := (1+X)^u*(numB r).comp (X^2)
  let Q := P*∏ i ∈ I, uniform (2*jumpLength i)
  have hP : HasShape P (2*(2*center r)+u) :=
    binomial_comp_square_shape _ _ _ hu (numB_shape r (by omega))
  have hP0 : 0 < P.coeff 0 := by
    dsimp [P]
    rw [show u=(u-1)+1 by omega,minimal_refinement_coeff_zero,numB_coeff_zero]
    exact b_pos r
  have hQ := (uniform_products_shape P _ hP hP0 I).1
  have hd := degree_sum I
  have hc := center_double r
  have htail := tail_center m r hrhi
  let c := center (2*m)-t
  have hdeg : 2*(2*center r)+u+(∑ i ∈ I,(2*jumpLength i-1))=2*c := by
    rw [hd,hcard]
    dsimp [I,c] at *
    omega
  rw [hdeg] at hQ
  have hmask : 4*s^2 ≤ 2*t+2 := by dsimp [t]; omega
  have hb := binomial_central_band Q c t s hQ hs hmask
  have he : sourceBlock m r=(1+X)^(2*t)*Q := by
    unfold sourceBlock Q P tailFactor
    rw [← paired_jumps I,← hsum,pow_add,pow_add]
    dsimp [I]
    ring
  have hcenter : (c:ℤ)+t-s=(center (2*m):ℤ)-s := by
    have h := center_double m
    dsimp [c,t]
    omega
  rw [he,← hcenter]
  exact hb

lemma choose_middle_lower (r : ℕ) : 2^r ≤ (2*r).choose r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hm : (2*r).choose r ≤ (2*r+1).choose r := Nat.choose_le_succ (2*r) r
    rw [pow_succ,show 2*(r+1)=2*r+1+1 by omega,
      Nat.choose_succ_succ',Nat.choose_symm_half]
    omega

lemma choose_lower (n r : ℕ) (h : 2*r ≤ n) : 2^r ≤ n.choose r :=
  (choose_middle_lower r).trans (Nat.choose_le_choose r h)

lemma budget32 (d : ℕ) (hd : 32 ≤ d) : 32*d*2^d ≤ 3^d := by
  induction d,hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ,pow_succ]
    have hh : 32*(d+1)*2 ≤ 3*(32*d) := by omega
    calc
      32*(d+1)*(2^d*2) = (32*(d+1)*2)*2^d := by ring
      _ ≤ (3*(32*d))*2^d := Nat.mul_le_mul_right _ hh
      _ = 3*(32*d*2^d) := by ring
      _ ≤ 3*3^d := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma power_two_three (s : ℕ) : (2:ℕ)^(3*s) ≤ 3^(2*s) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [show 3*(s+1)=3*s+3 by omega,show 2*(s+1)=2*s+2 by omega,
      pow_add,pow_add]
    norm_num
    omega

lemma top_choose_budget (m s : ℕ) (hm : 64 ≤ m) (hs : 1 ≤ s)
    (hT : 16*s^2 ≤ m) :
    4*m*2^(2*m) ≤ 3^(m-1)*(2*(m-1)).choose (m-1-s) := by
  have hs' := linear_offset m s hs hT
  let d := m-1-2*s
  let r := m-1-s
  have hd : 32 ≤ d := by dsimp [d]; omega
  have hdm : m ≤ 2*d := by dsimp [d]; omega
  have he1 : d+2*s=m-1 := by dsimp [d]; omega
  have he2 : d+3*s+r=2*m-2 := by dsimp [d,r]; omega
  have h := Nat.mul_le_mul (budget32 d hd) (power_two_three s)
  have h' : 32*d*2^(d+3*s) ≤ 3^(m-1) := by
    rw [pow_add,← he1,pow_add]
    simpa only [mul_assoc] using h
  have hmul : 32*d*2^(2*m-2) ≤ 3^(m-1)*2^r := by
    rw [← he2,pow_add]
    simpa only [mul_assoc] using Nat.mul_le_mul_right (2^r) h'
  have hchoose := choose_lower (2*(m-1)) r (by dsimp [r]; omega)
  have hpow : 2^(2*m)=(2:ℕ)^(2*m-2)*4 := by
    rw [show 2*m=2*m-2+2 by omega,pow_add]
    norm_num
  calc
    4*m*2^(2*m) = (16*m)*2^(2*m-2) := by rw [hpow]; ring
    _ ≤ 32*d*2^(2*m-2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 3^(m-1)*2^r := hmul
    _ ≤ _ := Nat.mul_le_mul_left _ hchoose

/-- Exact binomial curvature, scaled by its positive denominator. -/
lemma binomial_curvature_id (t s : ℕ) (hs : s<t) :
    (((t:ℤ)+1)^2-(s:ℤ)^2) *
        curvature ((1+X : ℤ[X])^(2*t)) ((t:ℤ)-s) =
      (2*(t:ℤ)+2-4*(s:ℤ)^2)*((2*t).choose (t-s):ℤ) := by
  let k := t-s
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hks : (k:ℤ)=(t:ℤ)-s := by dsimp [k]; omega
  have hL0 : (2*t).choose k*k=(2*t).choose (k-1)*(2*t-(k-1)) := by
    simpa only [Nat.sub_add_cancel hk] using Nat.choose_succ_right_eq (2*t) (k-1)
  have hR0 := Nat.choose_succ_right_eq (2*t) k
  have hL : ((2*t).choose k:ℤ)*(k:ℤ)=
      ((2*t).choose (k-1):ℤ)*((2*t-(k-1):ℕ):ℤ) := by exact_mod_cast hL0
  have hR : ((2*t).choose (k+1):ℤ)*((k:ℤ)+1)=
      ((2*t).choose k:ℤ)*((2*t-k:ℕ):ℤ) := by exact_mod_cast hR0
  rw [Nat.cast_sub (show k-1≤2*t by dsimp [k]; omega),Nat.cast_sub hk] at hL
  rw [Nat.cast_sub (show k≤2*t by dsimp [k]; omega)] at hR
  push_cast at hL hR
  rw [hks] at hL hR
  rw [← hks,curvature,
    show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega]
  simp only [intCoeff_nat,coeff_one_add_X_pow]
  change _ = (2*(t:ℤ)+2-4*(s:ℤ)^2)*((2*t).choose k:ℤ)
  linear_combination ((t:ℤ)-s+1)*hL - ((t:ℤ)+s+1)*hR

lemma top_mask_margin (m s : ℕ) (hm : 64 ≤ m) (hs : 1 ≤ s)
    (hT : 16*s^2 ≤ m) :
    4*(2:ℤ)^(2*m) ≤ 3^(m-1)*
      curvature ((1+X : ℤ[X])^(2*(m-1))) (((m-1:ℕ):ℤ)-s) := by
  have hs' := linear_offset m s hs hT
  let v := curvature ((1+X : ℤ[X])^(2*(m-1))) (((m-1:ℕ):ℤ)-s)
  let B : ℤ := (2*(m-1)).choose (m-1-s)
  let D : ℤ := (m:ℤ)^2-(s:ℤ)^2
  let N : ℤ := 2*(m:ℤ)-4*(s:ℤ)^2
  have hid := binomial_curvature_id (m-1) s (by omega)
  have hmcast : ((m-1:ℕ):ℤ)+1=(m:ℤ) := by omega
  have hNcast : 2*((m-1:ℕ):ℤ)+2=2*(m:ℤ) := by omega
  rw [hmcast,hNcast] at hid
  change D*v=N*B at hid
  have hDz : 0<D := by
    have h := mul_pos (show 0<(m:ℤ)-s by omega) (show 0<(m:ℤ)+s by omega)
    dsimp [D]
    nlinarith only [h]
  have hDupper : D≤(m:ℤ)^2 := by dsimp [D]; nlinarith only [sq_nonneg (s:ℤ)]
  have hTz : 16*(s:ℤ)^2 ≤ (m:ℤ) := by exact_mod_cast hT
  have hN : (m:ℤ)≤N := by dsimp [N]; nlinarith only [hTz,sq_nonneg (s:ℤ)]
  have hB : 0≤B := by dsimp [B]; positivity
  have hv : 0≤v := by
    have h := mul_nonneg (show 0≤N by omega) hB
    rw [← hid] at h
    exact nonneg_of_mul_nonneg_right h hDz
  have hupper := mul_le_mul_of_nonneg_right hDupper hv
  have hlower := mul_le_mul_of_nonneg_right hN hB
  have hvB : B≤(m:ℤ)*v := by
    by_contra! hn
    have hh := mul_pos (show 0<(m:ℤ) by omega) (sub_pos.mpr hn)
    nlinarith only [hid,hupper,hlower,hh]
  have hbudget : 4*(m:ℤ)*2^(2*m) ≤ 3^(m-1)*B := by
    dsimp [B]
    exact_mod_cast top_choose_budget m s hm hs hT
  have hpay := mul_le_mul_of_nonneg_left hvB (show 0≤(3:ℤ)^(m-1) by positivity)
  change 4*(2:ℤ)^(2*m) ≤ 3^(m-1)*v
  by_contra! hn
  have hh := mul_pos (show 0<(m:ℤ) by omega) (sub_pos.mpr hn)
  nlinarith only [hbudget,hpay,hh]

end
end Swarm.BBFM7.UpperBand
