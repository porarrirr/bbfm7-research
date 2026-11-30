import BBFM.Binary.GeometricCentral
import BBFM.Binary.Growth

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.LinearBand

/-- Moving one binomial coefficient down from near the middle costs
    at most a factor of two. -/
lemma choose_down_two (N j : ℕ) (hj : 1 ≤ j) (hr : N-(j-1) ≤ 2*j) :
    N.choose j ≤ 2*N.choose (j-1) := by
  have he : N.choose j*j = N.choose (j-1)*(N-(j-1)) := by
    simpa only [Nat.sub_add_cancel hj] using Nat.choose_succ_right_eq N (j-1)
  have hmul := Nat.mul_le_mul_left (N.choose (j-1)) hr
  have hh : N.choose j*j ≤ (2*N.choose (j-1))*j := by
    rw [he]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hmul
  have hz : (N.choose j:ℤ)*(j:ℤ) ≤ (2*(N.choose (j-1):ℤ))*(j:ℤ) := by
    exact_mod_cast hh
  exact_mod_cast (le_of_mul_le_mul_right hz (show 0 < (j:ℤ) by omega))

theorem central_choose_loss (v d : ℕ) (hv : 63 ≤ v) (hd : 64*d ≤ v+1) :
    (2*v-3).choose (v-2) ≤ 2^d*(2*v-3).choose (v-2-d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := ih (by omega)
    have hj := choose_down_two (2*v-3) (v-2-d) (by omega) (by omega)
    have hstep := Nat.mul_le_mul_left (2^d) hj
    rw [show v-2-d-1=v-2-(d+1) by omega] at hstep
    rw [pow_succ]
    calc
      _ ≤ 2^d*(2*v-3).choose (v-2-d) := hh
      _ ≤ 2^d*(2*(2*v-3).choose (v-2-(d+1))) := hstep
      _ = _ := by ring

/-- Extend the triangle's first-difference estimate by p places to the
    left of the old window; the loss is at most 2^p. -/
theorem extended_triangle_difference (v p B z : ℕ) (hv : 63 ≤ v)
    (hp : 64*p ≤ v+1) (hB : 2*v-2 ≤ B)
    (hzlo : v-p ≤ z) (hzhi : z ≤ B+v-3) :
    ((2*v-3).choose (v-2):ℤ) ≤ (2:ℤ)^p *
      ((((1+X)^ (2*v-3) : ℤ[X])*(uniform B)^2).coeff z -
        (((1+X)^(2*v-3) : ℤ[X])*(uniform B)^2).coeff (z-1)) := by
  have hp1 : 1 ≤ (2:ℤ)^p := by
    have hh : 0 < (2:ℤ)^p := by positivity
    omega
  by_cases hmid : v-2 ≤ z
  · have hh := triangle_binomial_difference (v-2) B z (by omega)
      (by omega) hmid (by omega)
    rw [show 2*(v-2)+1=2*v-3 by omega] at hh
    have hnn : 0 ≤ ((2*v-3).choose (v-2):ℤ) := by positivity
    exact hh.trans (by
      have h0 := mul_le_mul_of_nonneg_right hp1 (hnn.trans hh)
      simpa only [one_mul] using h0)
  · let d := v-2-z
    have hd : d ≤ p := by dsimp [d]; omega
    have hcmp := central_choose_loss v d hv (by omega)
    rw [show v-2-d=z by dsimp [d]; omega] at hcmp
    have hpow : (2:ℕ)^d ≤ 2^p := pow_le_pow_right₀ (by decide) hd
    have hcmp' := hcmp.trans (Nat.mul_le_mul_right ((2*v-3).choose z) hpow)
    have hcmpZ : ((2*v-3).choose (v-2):ℤ) ≤ (2:ℤ)^p*((2*v-3).choose z:ℤ) := by
      exact_mod_cast hcmp'
    have hzB : z < B := by omega
    have hz1 : 1 ≤ z := by omega
    rw [triangle_difference _ _ _ hz1,ite_eq_right (by omega : ¬ B ≤ z),
      sub_zero,coeff_mul_uniform_low _ _ _ hzB]
    simp only [coeff_one_add_X_pow]
    have hprefix : ((2*v-3).choose z:ℤ) ≤
        ∑ i ∈ range (z+1), ((2*v-3).choose i:ℤ) :=
      single_le_sum (fun i _ => Int.natCast_nonneg _) (mem_range.mpr (by omega))
    exact hcmpZ.trans (mul_le_mul_of_nonneg_left hprefix (by positivity))

lemma floor_four_power (v : ℕ) (hv : 63 ≤ v) :
    96*v ≤ (2:ℕ)^(v/4) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hsmall : v < 67
    · interval_cases v <;> norm_num
    · have hh := ih (v-4) (by omega) (by omega)
      rw [show v/4=(v-4)/4+1 by omega,pow_succ]
      omega

lemma three_two_le_four (v : ℕ) :
    (3:ℕ)^v*2^(v/3) ≤ 4^v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hsmall : v < 3
    · interval_cases v <;> norm_num
    · have hh := ih (v-3) (by omega)
      have he3 : (3:ℕ)^v=3^(v-3)*27 := by
        conv_lhs => rw [show v=v-3+3 by omega,pow_add]
        norm_num
      have he4 : (4:ℕ)^v=4^(v-3)*64 := by
        conv_lhs => rw [show v=v-3+3 by omega,pow_add]
        norm_num
      rw [he3,he4,show v/3=(v-3)/3+1 by omega,pow_succ]
      calc
        _ = 54*(3^(v-3)*2^((v-3)/3)) := by ring
        _ ≤ 54*4^(v-3) := Nat.mul_le_mul_left _ hh
        _ ≤ 64*4^(v-3) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

/-- The central binomial growth surplus pays a dyadic loss 2^p, with p
    a small *linear* fraction of v. -/
theorem extended_choose_budget (v p : ℕ) (hv : 63 ≤ v) (hp : 64*p ≤ v+1) :
    2^p*2*3^(2*v) ≤ 3^(v-1)*(2*v-3).choose (v-2) := by
  have he : p+v/4 ≤ v/3 := by omega
  have hf := floor_four_power v hv
  have hsmall : 48*(2*v-2) ≤ 2^(v/4) := by omega
  have hpow : (2:ℕ)^(p+v/4) ≤ 2^(v/3) :=
    pow_le_pow_right₀ (by decide) he
  have hA : 48*(2*v-2)*2^p ≤ 2^(v/3) := by
    calc
      _ ≤ 2^(v/4)*2^p := Nat.mul_le_mul_right _ hsmall
      _ = 2^(p+v/4) := by rw [pow_add]; ring
      _ ≤ _ := hpow
  have hB : 48*(2*v-2)*2^p*3^v ≤ 4^v := by
    exact (Nat.mul_le_mul_right (3^v) hA).trans (by
      simpa only [mul_comm] using three_two_le_four v)
  have he3 : (3:ℕ)^(2*v)=3^(v-1)*3^v*3 := by
    rw [← pow_add,← pow_succ]
    congr 1
    omega
  have he4 : (4:ℕ)^v=8*2^(2*v-3) := by
    rw [show (4:ℕ)=2^2 by norm_num,← pow_mul,
      show 2*v=(2*v-3)+3 by omega,pow_add]
    norm_num
    ring
  have hC : 8*((2*v-2)*(2^p*2*3^(2*v))) ≤
      8*(3^(v-1)*2^(2*v-3)) := by
    calc
      _ = 3^(v-1)*(48*(2*v-2)*2^p*3^v) := by rw [he3]; ring
      _ ≤ 3^(v-1)*4^v := Nat.mul_le_mul_left _ hB
      _ = _ := by rw [he4]; ring
  have hD := (Nat.mul_le_mul_left_iff (by decide : 0 < 8)).mp hC
  have havg := central_binomial_average v (by omega)
  have hE := Nat.mul_le_mul_left (3^(v-1)) havg
  apply (Nat.mul_le_mul_left_iff (show 0 < 2*v-2 by omega)).mp
  calc
    _ ≤ 3^(v-1)*2^(2*v-3) := hD
    _ ≤ _ := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hE

/-- The earlier triangle transfer remains quantitative on a wider window.
    The cost is an explicit factor 2^p rather than a new induction premise. -/
theorem central_slope_transfer_extended (P : ℤ[X]) (c W v p : ℕ) (K : ℤ)
    (hv : 63 ≤ v) (hp : 64*p ≤ v+1) (hW : W < c) (hvW : v+1 ≤ W)
    (hK : 0 ≤ K) (hP : HasShape P (2*c))
    (hslope : ∀ k, c-W ≤ k → k ≤ c → K ≤ P.coeff k-P.coeff (k-1))
    (k : ℕ) (hklo : v+2*c-(2*v+2+p) ≤ k) (hkhi : k < v+2*c) :
    K*((2*v-3).choose (v-2):ℤ) ≤ (2:ℤ)^p *
      ((((1+X)^(2*v-1))*P.comp (X^2)).coeff k -
        (((1+X)^(2*v-1))*P.comp (X^2)).coeff (k-1)) := by
  let Q := P-C K*centeredTriangle c W
  have hQdata := centeredTriangle_subtract P c W K hW hK hP.support hP.symm
    hP.nonneg (fun j hj => hP.mono j (by omega)) hslope
  have hQ : HasShape Q (2*c) :=
    ⟨hQdata.1,hQdata.2.1,hQdata.2.2.1,fun j hj => hQdata.2.2.2 j (by omega)⟩
  let B := ((1+X)^(2*v-1))*Q.comp (X^2)
  have hB := binomial_comp_square_shape Q (2*c) (2*v-1) (by omega) hQ
  have hBdiff : 0 ≤ B.coeff k-B.coeff (k-1) := by
    have hh := hB.mono (k-1) (by omega)
    simpa only [show k-1+1=k by omega,sub_nonneg] using hh
  let u := 2*(c-W)
  let T : ℤ[X] := (1+X)^(2*v-3)*(uniform (2*W+2))^2
  have hdecomp : ((1+X)^(2*v-1))*P.comp (X^2) =
      B+C K*(X^u*T) := by
    dsimp only [B,Q,u,T]
    rw [← triangle_smoothing c W v (by omega)]
    simp only [sub_comp,mul_comp,C_comp]
    ring
  have hku : u+1 ≤ k := by dsimp [u]; omega
  have hcoeff (j : ℕ) (hj : u ≤ j) :
      (((1+X)^(2*v-1))*P.comp (X^2)).coeff j =
        B.coeff j+K*T.coeff (j-u) := by
    rw [hdecomp,coeff_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_left hj]
  have hT := extended_triangle_difference v p (2*W+2) (k-u)
    hv hp (by omega) (by dsimp [u]; omega) (by dsimp [u]; omega)
  change ((2*v-3).choose (v-2):ℤ) ≤ (2:ℤ)^p*
    (T.coeff (k-u)-T.coeff (k-u-1)) at hT
  rw [hcoeff k (by omega),hcoeff (k-1) (by omega),
    show k-1-u=k-u-1 by omega]
  have h1 := mul_le_mul_of_nonneg_left hT hK
  have h2 := mul_nonneg (show 0 ≤ (2:ℤ)^p by positivity) hBdiff
  nlinarith only [h1,h2]

lemma center_even_three (v : ℕ) (hv : 2 ≤ v) :
    6*v ≤ 2*center (2*v)+8 := by
  have hh : (∑ j ∈ range 3, 2^j*((2*v)/2^(j+1))) ≤ center (2*v) := by
    unfold center
    exact sum_le_sum_of_subset (range_mono (by omega))
  norm_num [sum_range_succ] at hh
  omega

lemma twice_two_le_three (n : ℕ) (hn : 2 ≤ n) :
    2*(2:ℤ)^n ≤ (3:ℤ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ,pow_succ]
    have hpos : 0 ≤ (3:ℤ)^n := by positivity
    nlinarith only [ih,hpos]

/-- Widen the established source-residual slope window using only the
    existing strong_even invariant and one extra binomial estimate. -/
theorem residual_extended_slopes (v p : ℕ) (hv : 63 ≤ v) (hp : 64*p ≤ v+1)
    (k : ℕ) (hklo : center (2*v)-(2*v+2+p) ≤ k) (hkhi : k < center (2*v)) :
    (3:ℤ)^(2*v) ≤ (residual (2*v)).coeff k-(residual (2*v)).coeff (k-1) := by
  let b := v/2
  let c := center (2*b)
  let W := 2*b+2
  have hhalf := strong_even b (by dsimp [b]; omega)
  have hW : W < c := center_window (2*b) (by dsimp [b]; omega)
  have hvc : center (2*v)=v+2*c := by
    rw [center_double,center_even_part v]
  have hbig := center_even_three v (by omega)
  have hk1 : 1 ≤ k := by omega
  have ht := central_slope_transfer_extended (numB (2*b)) c W v p
    ((3:ℤ)^(2*b)) hv hp hW (by dsimp [b,W]; omega) (by positivity)
    hhalf.sourceShape hhalf.slopes k (by omega) (by omega)
  have hcomp : (numB (2*b)).comp (X^2)=(numB v).comp (X^2) := by
    rw [numB_even_part v]
  rw [hcomp] at ht
  have hpow : (3:ℤ)^(v-1) ≤ 3^(2*b) :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [b]; omega)
  have hbudget : (2:ℤ)^p*2*3^(2*v) ≤ 3^(v-1)*((2*v-3).choose (v-2):ℤ) := by
    exact_mod_cast extended_choose_budget v p hv hp
  have hm := hbudget.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans ht)
  have hsmooth : 2*(3:ℤ)^(2*v) ≤
      (smoothing v).coeff k-(smoothing v).coeff (k-1) := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℤ)^p by positivity)
    simpa only [smoothing,mul_assoc] using hm
  have hprev := strong_even (v-1) (by omega)
  have hgeom := geometric_residual_mono v (by omega)
    (by rw [center_double]; omega) hprev.residualShape (k-1) (by omega)
  rw [show k-1+1=k by omega] at hgeom
  have hcorr := (signedCorrection_difference_bounds (v-1) k).1
  rw [show 2*(v-1)+2=2*v by omega] at hcorr
  have hA := (amplitude_bounds (2*v)).2
  have hpay := twice_two_le_three (2*v) (by omega)
  rw [residual_step v (by omega),coeff_add,coeff_add,coeff_add,coeff_add]
  linarith only [hsmooth,hgeom,hcorr,hA,hpay]

end Swarm.BBFM7.LinearBand
