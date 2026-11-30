import Swarm.Contributions.BBFM7ThirdResidual

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.ThirdResidual

set_option maxHeartbeats 0

lemma centeredStrip_degree (P : ℤ[X]) (c : ℕ) (hP : P.natDegree ≤ 2*c) :
    (centeredStrip P c).natDegree ≤ 2*c-1 := by
  unfold centeredStrip
  rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  apply Nat.sub_le_sub_right
  apply (natDegree_sub_le _ _).trans
  apply max_le hP
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma centeredStrip_reflect (P : ℤ[X]) (c : ℕ) (hc : 0 < c)
    (hd : P.natDegree ≤ 2*c) (hr : P.reflect (2*c)=P) :
    (centeredStrip P c).reflect (2*c-1)=centeredStrip P c := by
  apply quotient_reflect _ _ _ (centeredStrip_degree P c hd) (centeredStrip_identity P c)
  rw [show 2*c-1+1=2*c by omega, reflect_sub, hr, reflect_C_mul_X_pow, revAt_le (by omega)]
  rw [show 2*c-c=c by omega]

lemma thirdResidual_degree (n : ℕ) :
    (thirdResidual n).natDegree ≤ 2*center n-3 := by
  have hd := secondResidual_degree n
  have h : (secondResidual n).natDegree ≤ 2*(center n-1) := by omega
  have hh := centeredStrip_degree (secondResidual n) (center n-1) h
  change (centeredStrip (secondResidual n) (center n-1)).natDegree ≤ _
  omega

lemma thirdResidual_reflect (n : ℕ) (hc : 1 < center n) :
    (thirdResidual n).reflect (2*center n-3)=thirdResidual n := by
  have hd := secondResidual_degree n
  have hr := secondResidual_reflect n (by omega)
  unfold thirdResidual
  rw [show 2*center n-3=2*(center n-1)-1 by omega]
  apply centeredStrip_reflect _ _ (by omega) (by omega)
  rwa [show 2*(center n-1)=2*center n-2 by omega]

lemma thirdCorrection_degree (m : ℕ) :
    (thirdCorrection m).natDegree ≤ 2*jumpLength m-5 := by
  have hd := secondCorrection_degree m
  have h : (secondCorrection m).natDegree ≤ 2*(jumpLength m-2) := by omega
  have hh := centeredStrip_degree (secondCorrection m) (jumpLength m-2) h
  change (centeredStrip (secondCorrection m) (jumpLength m-2)).natDegree ≤ _
  omega

lemma secondResidual_coeff_zero (n : ℕ) (hc : 0 < center n) :
    (secondResidual n).coeff 0 = b n := by
  have h := congrArg (fun P : ℤ[X] => P.coeff 0) (secondResidual_identity n hc)
  simpa [mul_coeff_zero, residual_coeff_zero n hc] using h

lemma thirdResidual_coeff_zero (n : ℕ) (hc : 1 < center n) :
    (thirdResidual n).coeff 0 = b n := by
  have h := congrArg (fun P : ℤ[X] => P.coeff 0) (thirdResidual_identity n)
  have hn : 0 ≠ center n-1 := by omega
  simpa [mul_coeff_zero, coeff_sub, coeff_C_mul, coeff_X_pow, hn, Ne.symm hn,
    secondResidual_coeff_zero n (by omega : 0 < center n)] using h

lemma quotient_coeff_bound (P Q : ℤ[X]) (h : (1+X)*Q=P)
    (M : ℤ) (_hM : 0 ≤ M) (hP : ∀ k, |P.coeff k| ≤ M) (k : ℕ) :
    |Q.coeff k| ≤ ((k : ℤ)+1)*M := by
  induction k with
  | zero =>
    have h0 := congrArg (fun F : ℤ[X] => F.coeff 0) h
    simp [mul_coeff_zero] at h0
    simpa [h0] using hP 0
  | succ k ih =>
    have hs := congrArg (fun F : ℤ[X] => F.coeff (k+1)) h
    simp only [add_mul, one_mul, coeff_add, coeff_X_mul] at hs
    have ha := abs_le.mp (hP (k+1))
    have hb := abs_le.mp ih
    push_cast
    apply abs_le.mpr
    constructor <;> linarith

lemma eval_neg_one_bound (P : ℤ[X]) (L : ℕ) (hL : P.natDegree < L)
    (M : ℤ) (hP : ∀ k, |P.coeff k| ≤ M) :
    |P.eval (-1)| ≤ (L : ℤ)*M := by
  rw [eval_eq_sum_range' hL]
  have hterm (i : ℕ) : -(M : ℤ) ≤ P.coeff i*(-1)^i ∧ P.coeff i*(-1)^i ≤ M := by
    have hh := abs_le.mp (hP i)
    rcases neg_one_pow_eq_or ℤ i with hs | hs <;> rw [hs] <;> constructor <;> linarith
  have hlo := sum_le_sum (s := range L) (fun i _ => (hterm i).1)
  have hhi := sum_le_sum (s := range L) (fun i _ => (hterm i).2)
  simp only [sum_const, card_range, nsmul_eq_mul] at hlo hhi
  apply abs_le.mpr
  constructor <;> linarith

/-- The second local correction has uniformly quadratic coefficient size. -/
theorem secondCorrection_coeff_bound (m k : ℕ) :
    |(secondCorrection m).coeff k| ≤ 2*(jumpLength m : ℤ)^2 := by
  have hq := jumpLength_two_le m
  have hq0 : 0 ≤ (jumpLength m : ℤ) := by positivity
  by_cases hk : k ≤ 2*jumpLength m-4
  · have h := quotient_coeff_bound _ _ (secondCorrection_identity m) (jumpLength m : ℤ)
      hq0 (fun j => abs_le.mpr (correction_coeff_bounds m j)) k
    have hki : (k : ℤ)+1 ≤ 2*(jumpLength m : ℤ) := by omega
    have hb := mul_le_mul_of_nonneg_right hki hq0
    nlinarith only [h,hb]
  · rw [coeff_eq_zero_of_natDegree_lt ((secondCorrection_degree m).trans_lt (by omega)), abs_zero]
    positivity

theorem secondCorrection_eval_bound (m : ℕ) :
    |(secondCorrection m).eval (-1)| ≤ 4*(jumpLength m : ℤ)^3 := by
  have hq := jumpLength_two_le m
  have h := eval_neg_one_bound (secondCorrection m) (2*jumpLength m)
    ((secondCorrection_degree m).trans_lt (by omega)) _
    (secondCorrection_coeff_bound m)
  push_cast at h
  nlinarith only [h]

lemma thirdCorrection_identity (m : ℕ) :
    (1+X)*thirdCorrection m =
      secondCorrection m-C ((secondCorrection m).eval (-1))*X^(jumpLength m-2) := by
  unfold thirdCorrection
  rw [centeredStrip_identity, correction_center_even_sign, one_mul]

theorem thirdCorrection_coeff_bound (m k : ℕ) :
    |(thirdCorrection m).coeff k| ≤ 12*(jumpLength m : ℤ)^4 := by
  let q : ℤ := jumpLength m
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast jumpLength_two_le m
  have hq0 : 0 ≤ q := by omega
  let P := secondCorrection m-C ((secondCorrection m).eval (-1))*X^(jumpLength m-2)
  have hP (j : ℕ) : |P.coeff j| ≤ 2*q^2+4*q^3 := by
    dsimp [P]
    rw [coeff_sub, coeff_C_mul, coeff_X_pow]
    have h1 := abs_le.mp (secondCorrection_coeff_bound m j)
    have h2 := abs_le.mp (secondCorrection_eval_bound m)
    change -(2*q^2) ≤ _ ∧ _ ≤ 2*q^2 at h1
    change -(4*q^3) ≤ _ ∧ _ ≤ 4*q^3 at h2
    split_ifs <;> apply abs_le.mpr <;> constructor <;> nlinarith
  by_cases hk : k ≤ 2*jumpLength m-5
  · have h := quotient_coeff_bound P _ (thirdCorrection_identity m) (2*q^2+4*q^3)
      (by positivity) hP k
    have hki : (k : ℤ)+1 ≤ 2*q := by dsimp [q]; have := jumpLength_two_le m; omega
    have hb := mul_le_mul_of_nonneg_right hki (show 0 ≤ 2*q^2+4*q^3 by positivity)
    have hslack := mul_nonneg (show 0 ≤ q-1 by omega) (show 0 ≤ 4*q^3 by positivity)
    change |(thirdCorrection m).coeff k| ≤ 12*q^4
    nlinarith only [h,hb,hslack]
  · rw [coeff_eq_zero_of_natDegree_lt ((thirdCorrection_degree m).trans_lt (by omega)), abs_zero]
    positivity

lemma secondResidual_two : secondResidual 2 = C (2 : ℤ) := by
  have hj : jump 0 = (1+X^2 : ℤ[X]) := by simpa using jump_even_index 0
  have h1 : numB 1=1 := by simpa [numB_zero] using numB_odd 0
  have hP : numB 2 = C (2 : ℤ)+C (2 : ℤ)*X+C (2 : ℤ)*X^2 := by
    have h := numB_even_recurrence 0
    norm_num at h
    rw [h,hj,numB_zero,h1]
    simp only [one_comp, mul_one]
    norm_num
    ring
  have hc : center 2=1 := by norm_num [center,sum_range_succ]
  have hA : amplitude 2=2 := by unfold amplitude; rw [hP]; norm_num
  apply mul_left_cancel₀ one_add_X_ne_zero
  rw [secondResidual_identity 2 (by omega)]
  apply mul_left_cancel₀ one_add_X_ne_zero
  rw [residual_identity,hP,hc,hA]
  norm_num
  ring

/-- A coarse but uniform polynomial-times-amplitude bound, sufficient for
absorbing all third-residual corrections in the central smoothing window. -/
theorem secondAmplitude_bound (m : ℕ) (hm : 1 ≤ m) :
    |secondAmplitude (2*m)| ≤ 16*(m : ℤ)^3*amplitude (2*m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num [secondAmplitude,secondResidual_two]
    have h := (amplitude_bounds 2).1
    omega
  | succ m hm ih =>
    rw [show 2*(m+1)=2*m+2 by omega, secondAmplitude_even m hm, amplitude_even]
    let q : ℤ := jumpLength m
    let A : ℤ := amplitude (2*m)
    let B : ℤ := secondAmplitude (2*m)
    let E : ℤ := (secondCorrection m).eval (-1)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hA : 0 ≤ A := (amplitude_bounds _).1.le
    have hql : q ≤ 2*((m : ℤ)+1) := by dsimp [q]; exact_mod_cast jumpLength_le m
    have hq2 := mul_nonneg (sub_nonneg.mpr hql) (show 0 ≤ 2*((m : ℤ)+1)+q by positivity)
    have hm0 : 0 ≤ (m : ℤ) := by positivity
    have hbudget : 16*(m : ℤ)^3+4*q^2 ≤ 16*((m : ℤ)+1)^3 := by
      nlinarith only [hq2,sq_nonneg (m : ℤ),hm0]
    have hscaled := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hq hA)
    have hB : |B| ≤ 16*(m : ℤ)^3*A := ih
    have hE : |E| ≤ 4*q^3 := secondCorrection_eval_bound m
    have hlo := add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp hB).1 hq)
      (mul_le_mul_of_nonneg_left (abs_le.mp hE).1 hA)
    have hhi := add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp hB).2 hq)
      (mul_le_mul_of_nonneg_left (abs_le.mp hE).2 hA)
    change |q*B+A*E| ≤ 16*((m+1 : ℕ) : ℤ)^3*(q*A)
    push_cast
    apply abs_le.mpr
    constructor <;> nlinarith only [hlo,hhi,hscaled]

noncomputable def thirdPerturbation (m : ℕ) : ℤ[X] :=
    C ((-1 : ℤ)^(center (2*m)-1)*secondAmplitude (2*m))*
      X^(center (2*m)-1)*correction m +
    C ((-1 : ℤ)^center (2*m)*amplitude (2*m))*
      X^center (2*m)*thirdCorrection m

lemma thirdPerturbation_low (m k : ℕ) (hk : k < center (2*m)-1) :
    (thirdPerturbation m).coeff k=0 := by
  unfold thirdPerturbation
  rw [coeff_add,mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',
    coeff_X_pow_mul',ite_eq_right (by omega : ¬ center (2*m)-1 ≤ k),
    ite_eq_right (by omega : ¬ center (2*m) ≤ k)]
  ring

lemma shifted_coeff_abs_bound (P : ℤ[X]) (s : ℕ) (a M : ℤ) (hM : 0 ≤ M)
    (hP : ∀ j, |P.coeff j| ≤ M) (k : ℕ) :
    |(C a*X^s*P).coeff k| ≤ |a| *M := by
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split_ifs with hk
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hP _) (abs_nonneg _)
  · simp only [mul_zero,abs_zero]
    positivity

theorem thirdPerturbation_bound (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    |(thirdPerturbation m).coeff k| ≤ 128*((m : ℤ)+1)^3*amplitude (2*m+2) := by
  let q : ℤ := jumpLength m
  let A : ℤ := amplitude (2*m)
  let B : ℤ := secondAmplitude (2*m)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hA : 0 ≤ A := (amplitude_bounds _).1.le
  have hB : |B| ≤ 16*(m : ℤ)^3*A := secondAmplitude_bound m hm
  have hlo : q ≤ 2*((m : ℤ)+1) := by dsimp [q]; exact_mod_cast jumpLength_le m
  have h1 := shifted_coeff_abs_bound (correction m) (center (2*m)-1)
    ((-1 : ℤ)^(center (2*m)-1)*B) q hq
    (fun j => abs_le.mpr (correction_coeff_bounds m j)) k
  have h2 := shifted_coeff_abs_bound (thirdCorrection m) (center (2*m))
    ((-1 : ℤ)^center (2*m)*A) (12*q^4) (by positivity)
    (fun j => thirdCorrection_coeff_bound m j) k
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hA] at h1 h2
  have hBq : |B| * q ≤ (16*(m : ℤ)^3*A)*q :=
    mul_le_mul_of_nonneg_right hB hq
  have h1' := h1.trans hBq
  have hcube : q^3 ≤ (2*((m : ℤ)+1))^3 := by
    exact pow_le_pow_left₀ hq hlo _
  have hmcube : (m : ℤ)^3 ≤ ((m : ℤ)+1)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hbudget : 16*(m : ℤ)^3+12*q^3 ≤ 128*((m : ℤ)+1)^3 := by
    nlinarith only [hcube,hmcube,show 0 ≤ ((m : ℤ)+1)^3 by positivity]
  have hh := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hq hA)
  rw [thirdPerturbation,coeff_add,amplitude_even]
  change |(C ((-1 : ℤ)^(center (2*m)-1)*B)*X^(center (2*m)-1)*correction m).coeff k+
    (C ((-1 : ℤ)^center (2*m)*A)*X^center (2*m)*thirdCorrection m).coeff k| ≤
    128*((m : ℤ)+1)^3*(q*A)
  have hl := abs_le.mp h1'
  have hu := abs_le.mp h2
  apply abs_le.mpr
  constructor <;> nlinarith only [hl.1,hl.2,hu.1,hu.2,hh]

/-- Simple exponential domination of all cubic correction budgets. -/
lemma third_smoothing_budget (m : ℕ) (hm : 48 ≤ m) :
    (1024 : ℤ)*((m : ℤ)+1)^3*2^(2*m+2) ≤ 3^(2*m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm3 : 0 ≤ (m : ℤ)-3 := by omega
    have h1 := mul_nonneg hm3 (sq_nonneg (m : ℤ))
    have h2 := mul_nonneg hm3 (show 0 ≤ (m : ℤ)+1 by positivity)
    have hc : ((m : ℤ)+2)^3 ≤ 2*((m : ℤ)+1)^3 := by
      nlinarith only [h1,h2]
    have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ (1024 : ℤ)*2^(2*m+2) by positivity)
    have hpow2 : (2 : ℤ)^(2*(m+1)+2)=2^(2*m+2)*4 := by
      rw [show 2*(m+1)+2=(2*m+2)+2 by omega,pow_add]; norm_num
    have hpow3 : (3 : ℤ)^(2*(m+1))=3^(2*m)*9 := by
      rw [show 2*(m+1)=2*m+2 by omega,pow_add]; norm_num
    rw [hpow2,hpow3]
    push_cast
    have hp : 0 ≤ (3 : ℤ)^(2*m) := by positivity
    nlinarith only [hh,ih,hp]

#print axioms secondCorrection_coeff_bound
#print axioms thirdCorrection_coeff_bound
#print axioms secondAmplitude_bound
#print axioms thirdPerturbation_bound
#print axioms third_smoothing_budget

end Swarm.BBFM7.ThirdResidual
