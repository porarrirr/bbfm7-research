import Swarm.Contributions.BBFM7ResidualCentralAssembly
import Mathlib.Data.Nat.Choose.Sum

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7CentralAndGeomPC
open Swarm.BBFM7.MassNormalization Swarm.BBFM7.ResidualCentralBlocks
namespace Swarm.BBFM7.ResidualCentralBudget

lemma shape_one : HasShape (1 : ℤ[X]) 0 := by
  constructor
  · intro k hk
    simp [coeff_one, show k ≠ 0 by omega]
  · intro k hk
    have : k=0 := by omega
    subst k
    simp
  · intro k
    simp [coeff_one]
    split_ifs <;> norm_num
  · intro k hk
    omega

lemma even_binomial_curvature_id (t u : ℕ) (hu : u < t) :
    (((t:ℤ)+1)^2-(u:ℤ)^2) * curvature ((1+X : ℤ[X])^(2*t)) ((t:ℤ)-u) =
      (2*((t:ℤ)+1)-4*(u:ℤ)^2)*((2*t).choose (t-u):ℤ) := by
  let k := t-u
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkt : k ≤ 2*t := by dsimp [k]; omega
  have hL0 : (2*t).choose k*k=(2*t).choose (k-1)*(2*t-(k-1)) := by
    simpa only [Nat.sub_add_cancel hk] using Nat.choose_succ_right_eq (2*t) (k-1)
  have hR0 := Nat.choose_succ_right_eq (2*t) k
  have hL : ((2*t).choose k:ℤ)*(k:ℤ)=
      ((2*t).choose (k-1):ℤ)*((2*t-(k-1):ℕ):ℤ) := by exact_mod_cast hL0
  have hR : ((2*t).choose (k+1):ℤ)*((k:ℤ)+1)=
      ((2*t).choose k:ℤ)*((2*t-k:ℕ):ℤ) := by exact_mod_cast hR0
  rw [Nat.cast_sub (show k-1≤2*t by omega), Nat.cast_sub hk] at hL
  rw [Nat.cast_sub hkt] at hR
  push_cast at hL hR
  have hks : (k:ℤ)=(t:ℤ)-u := by dsimp [k]; omega
  rw [hks] at hL hR
  rw [← hks, curvature, show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega]
  simp only [intCoeff_nat, coeff_one_add_X_pow]
  change _ = (2*((t:ℤ)+1)-4*(u:ℤ)^2)*((2*t).choose k:ℤ)
  linear_combination ((t:ℤ)-u+1)*hL - ((t:ℤ)+u+1)*hR

lemma even_binomial_curvature_lower (t u : ℕ) (hu : u<t)
    (hb : 4*u^2 ≤ t+1) :
    ((2*t).choose (t-u):ℤ) ≤
      ((t:ℤ)+1)*curvature ((1+X : ℤ[X])^(2*t)) ((t:ℤ)-u) := by
  let D : ℤ := ((t:ℤ)+1)^2-(u:ℤ)^2
  let N : ℤ := 2*((t:ℤ)+1)-4*(u:ℤ)^2
  let B : ℤ := (2*t).choose (t-u)
  let v := curvature ((1+X : ℤ[X])^(2*t)) ((t:ℤ)-u)
  have he : D*v=N*B := even_binomial_curvature_id t u hu
  have hd : 0<D := by
    have h := mul_pos (show 0<(t:ℤ)+1-u by omega) (show 0<(t:ℤ)+1+u by omega)
    dsimp [D]
    nlinarith only [h]
  have hn : (t:ℤ)+1≤N := by
    have hbz : (4:ℤ)*(u:ℤ)^2≤(t:ℤ)+1 := by exact_mod_cast hb
    dsimp [N]
    omega
  have hb0 : 0≤B := by dsimp [B]; positivity
  have hv : 0≤v := by
    have hh := mul_nonneg (show 0≤N by omega) hb0
    rw [← he] at hh
    exact nonneg_of_mul_nonneg_right hh hd
  have hdu : D≤((t:ℤ)+1)^2 := by dsimp [D]; nlinarith only [sq_nonneg (u:ℤ)]
  have h1 := mul_le_mul_of_nonneg_right hdu hv
  have h2 := mul_le_mul_of_nonneg_right hn hb0
  change B≤((t:ℤ)+1)*v
  apply le_of_mul_le_mul_left _ (show 0<(t:ℤ)+1 by positivity)
  nlinarith only [h1,h2,he]

lemma odd_binomial_curvature_lower (t u : ℕ) (hu : u<t)
    (hb : 8*(u+1)^2≤t+1) :
    ((2*t).choose (t-u):ℤ) ≤
      ((t:ℤ)+1)*curvature ((1+X : ℤ[X])^(2*t+1)) ((t:ℤ)-u) := by
  have h4 : 4*u^2≤t+1 := by
    nlinarith [Nat.zero_le u]
  have h0 := even_binomial_curvature_lower t u hu h4
  have hbz : (8:ℤ)*((u:ℤ)+1)^2≤(t:ℤ)+1 := by exact_mod_cast hb
  have hcond : 2*(2*((u+1:ℕ):ℤ)-1)^2≤(t:ℤ)+1 := by
    push_cast
    nlinarith [show (0:ℤ)≤u by positivity]
  have hh := binomial_central_concavity (1:ℤ[X]) 0 t (u+1)
    (by simpa using shape_one) (Or.inr hcond)
  simp only [mul_one, zero_add, Nat.cast_add, Nat.cast_one] at hh
  have he : (t:ℤ)-u-1=(t:ℤ)-((u:ℤ)+1) := by ring
  rw [pow_succ', curvature_bernoulli, he]
  have hs := mul_nonneg (show 0≤(t:ℤ)+1 by positivity) hh
  nlinarith only [h0,hs]

lemma central_choose_average (t r : ℕ) (hr : r≤t) :
    (2:ℤ)^(2*r)≤((2*r+1:ℕ):ℤ)*((2*t).choose r:ℤ) := by
  have hav : 2^(2*r) ≤ (2*r+1)*(2*r).choose r := by
    rw [← Nat.sum_range_choose]
    calc
      ∑ j ∈ range (2*r+1), (2*r).choose j ≤
          ∑ _j ∈ range (2*r+1), (2*r).choose r := by
        apply sum_le_sum
        intro j hj
        simpa [show (2*r)/2=r by omega] using Nat.choose_le_middle j (2*r)
      _ = _ := by simp
  have hmono := Nat.choose_le_choose r (show 2*r≤2*t by omega)
  exact_mod_cast hav.trans (Nat.mul_le_mul_left (2*r+1) hmono)

lemma mass_ratio_power (m : ℕ) : (5:ℤ)^(m/2)*2^(m/4) ≤ 3^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m<4
    · interval_cases m <;> norm_num
    · let q := m-4
      have hq : q<m := by dsimp [q]; omega
      have h := ih q hq
      have hm4 : m=q+4 := by dsimp [q]; omega
      have h2 : m/2=q/2+2 := by dsimp [q]; omega
      have h4 : m/4=q/4+1 := by dsimp [q]; omega
      rw [h2,h4,hm4,pow_add,pow_add,pow_add]
      norm_num
      have hn : 0≤(3:ℤ)^q := by positivity
      nlinarith only [h,hn]

lemma pow2_pays_quadratic (q : ℕ) (hq : 128≤q) :
    24576*((q:ℤ)+1)^2≤(2:ℤ)^q := by
  induction q,hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [show (2:ℤ)^(q+1)=2*(2:ℤ)^q by rw [pow_succ]; ring]
    push_cast
    have hqz : (128:ℤ)≤q := by exact_mod_cast hq
    have hratio : ((q:ℤ)+1+1)^2 ≤ 2*((q:ℤ)+1)^2 := by nlinarith only [hqz]
    have ih2 := mul_le_mul_of_nonneg_left ih (show 0≤(2:ℤ) by norm_num)
    nlinarith only [ih2, hratio]

/-- All constants in the absorption estimate are explicit and integral. -/
theorem power_absorption (m u : ℕ) (hm : 1024≤m) (hu : 64*(u+1)^2≤m) :
    128*(m:ℤ)^2*4^u*5^(m/2) ≤ (3:ℤ)^(m-1) := by
  let q := m/8
  have hq : 128≤q := by dsimp [q]; omega
  have hu1 : u+1≤(u+1)^2 := by nlinarith [Nat.zero_le u]
  have hm64 : 64*(u+1)≤m := by omega
  have hindex : 2*u+q≤m/4 := by dsimp [q]; omega
  have hpow : (2:ℤ)^(2*u+q)≤2^(m/4) :=
    pow_le_pow_right₀ (by norm_num) hindex
  have hprod := mul_le_mul_of_nonneg_left hpow (show 0≤(5:ℤ)^(m/2) by positivity)
  have hb := mass_ratio_power m
  have hp : (2:ℤ)^(2*u+q)=4^u*2^q := by rw [pow_add,pow_mul]; norm_num
  rw [hp] at hprod
  have hlarge := hprod.trans hb
  have hquad := pow2_pays_quadratic q hq
  have hmz : (m:ℤ)≤8*((q:ℤ)+1) := by dsimp [q]; omega
  have hsquares : (m:ℤ)^2≤64*((q:ℤ)+1)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hmz)
      (show 0≤8*((q:ℤ)+1)+m by positivity)
    nlinarith only [h]
  have hq2 : 384*(m:ℤ)^2≤(2:ℤ)^q := by nlinarith only [hquad,hsquares]
  have hpaid := mul_le_mul_of_nonneg_left hq2 (show 0≤(5:ℤ)^(m/2)*4^u by positivity)
  have h3 : (3:ℤ)^m=3^(m-1)*3 := by
    rw [← pow_succ, show m-1+1=m by omega]
  rw [h3] at hlarge
  nlinarith only [hpaid,hlarge]

/-- The odd binomial peak, weighted by the known source central slope,
pays the whole exponential prefix mass budget. -/
theorem binomial_pays_prefix (m u : ℕ) (hm : 1024≤m)
    (hu : 64*(u+1)^2≤m) :
    4*(2:ℤ)^(2*m)*5^(m/2) ≤ 3^(m-1)*
      curvature ((1+X : ℤ[X])^(2*(m-2)+1)) (((m-2:ℕ):ℤ)-u) := by
  let t := m-2
  let r := t-u
  let v := curvature ((1+X : ℤ[X])^(2*t+1)) ((t:ℤ)-u)
  have hu1 : u+1≤(u+1)^2 := by nlinarith [Nat.zero_le u]
  have hsmall : u<t := by dsimp [t]; omega
  have hband : 8*(u+1)^2≤t+1 := by dsimp [t]; omega
  have hv := odd_binomial_curvature_lower t u hsmall hband
  change ((2*t).choose r:ℤ)≤((t:ℤ)+1)*v at hv
  have hv0 : 0≤v := by
    apply nonneg_of_mul_nonneg_right _ (show 0<(t:ℤ)+1 by positivity)
    exact (show 0≤((2*t).choose r:ℤ) by positivity).trans hv
  have ha := central_choose_average t r (by dsimp [r]; omega)
  have h1 : ((2*r+1:ℕ):ℤ)≤2*(m:ℤ) := by dsimp [r,t]; omega
  have h2 : (t:ℤ)+1≤(m:ℤ) := by dsimp [t]; omega
  have h4 := mul_le_mul_of_nonneg_right h1 (show 0≤((2*t).choose r:ℤ) by positivity)
  have h5 := mul_le_mul_of_nonneg_right h2 hv0
  have hpowB := ha.trans h4
  have hBv := hv.trans h5
  have h2mBv := mul_le_mul_of_nonneg_left hBv (show 0≤2*(m:ℤ) by positivity)
  have hlow0 := hpowB.trans h2mBv
  have hlow : (2:ℤ)^(2*r)≤2*(m:ℤ)^2*v := by
    have hsimpl : 2*(m:ℤ)*((m:ℤ)*v)=2*(m:ℤ)^2*v := by ring
    rw [← hsimpl]
    exact hlow0
  have hp : (2:ℤ)^(2*m)=(2:ℤ)^(2*r)*16*4^u := by
    have he : 2*m=2*r+4+2*u := by dsimp [r,t]; omega
    rw [he,pow_add,pow_add]
    have hu2 : (2:ℤ)^(2*u)=4^u := by
      rw [pow_mul (2:ℤ) 2 u]
      norm_num
    rw [hu2]
    norm_num
  have hbudget := power_absorption m u hm hu
  have hpay := mul_le_mul_of_nonneg_right hbudget hv0
  have hlow' := mul_le_mul_of_nonneg_left hlow (show 0≤(64:ℤ)*4^u*5^(m/2) by positivity)
  change 4*(2:ℤ)^(2*m)*5^(m/2)≤3^(m-1)*v
  rw [hp]
  nlinarith only [hpay,hlow']

#print axioms power_absorption
#print axioms binomial_pays_prefix
end Swarm.BBFM7.ResidualCentralBudget
