import BBFM.Binary.GeometricCentral
import BBFM.Binary.UniformProducts

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.ThirdResidual

set_option maxHeartbeats 0

/-- Generic removal of the alternating mass at a specified center. -/
noncomputable def centeredStrip (P : ℤ[X]) (c : ℕ) : ℤ[X] :=
  (P - C ((-1 : ℤ)^c * P.eval (-1)) * X^c) /ₘ (X - C (-1))

lemma sign_square (c : ℕ) : (-1 : ℤ)^c * (-1 : ℤ)^c = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma scalar_pow_mul (b q : ℤ) (u v : ℕ) :
    C b * X^u * (C q * X^v) = C (b*q) * (X^u * X^v) := by
  rw [mul_assoc, X_pow_mul, ← mul_assoc, ← mul_assoc, ← C_mul, mul_assoc,
    mul_comm (X^v) (X^u)]

lemma sign_pred (c : ℕ) (hc : 0 < c) :
    (-1 : ℤ)^(c-1) = -(-1 : ℤ)^c := by
  have h : (-1 : ℤ)^c = (-1 : ℤ)^(c-1)*(-1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ c)]
  linarith

theorem centeredStrip_identity (P : ℤ[X]) (c : ℕ) :
    (1+X)*centeredStrip P c = P - C ((-1 : ℤ)^c * P.eval (-1))*X^c := by
  have he : (1+X : ℤ[X]) = X - C (-1) := by simp; ring
  rw [he, centeredStrip]
  apply mul_divByMonic_eq_iff_isRoot.mpr
  unfold IsRoot
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  have h := sign_square c
  calc
    P.eval (-1) - ((-1 : ℤ)^c * P.eval (-1)) * (-1)^c =
        P.eval (-1) * (1-((-1 : ℤ)^c * (-1)^c)) := by ring
    _ = 0 := by rw [h]; ring

lemma odd_reflect_root (P : ℤ[X]) (c : ℕ) (hc : 0 < c)
    (hd : P.natDegree ≤ 2*c-1) (hr : P.reflect (2*c-1) = P) :
    P.eval (-1) = 0 := by
  let : Invertible (-1 : ℤ) := ⟨-1, by norm_num, by norm_num⟩
  have hi : ⅟(-1 : ℤ) = -1 := rfl
  have h := eval₂_reflect_mul_pow (RingHom.id ℤ) (-1 : ℤ) (2*c-1) P hd
  rw [hi, hr] at h
  change P.eval (-1) * (-1 : ℤ)^(2*c-1) = P.eval (-1) at h
  have he : (-1 : ℤ)^(2*c-1) = -1 := by
    rw [show 2*c-1=2*(c-1)+1 by omega, pow_add, pow_mul]
    norm_num
  rw [he] at h
  omega

noncomputable def secondResidual (n : ℕ) : ℤ[X] :=
  residual n /ₘ (X - C (-1))

noncomputable def secondCorrection (m : ℕ) : ℤ[X] :=
  correction m /ₘ (X - C (-1))

noncomputable def secondAmplitude (n : ℕ) : ℤ := (secondResidual n).eval (-1)

noncomputable def thirdResidual (n : ℕ) : ℤ[X] :=
  centeredStrip (secondResidual n) (center n-1)

noncomputable def thirdCorrection (m : ℕ) : ℤ[X] :=
  centeredStrip (secondCorrection m) (jumpLength m-2)

theorem secondResidual_identity (n : ℕ) (hc : 0 < center n) :
    (1+X)*secondResidual n = residual n := by
  have he : (1+X : ℤ[X]) = X - C (-1) := by simp; ring
  rw [he, secondResidual]
  apply mul_divByMonic_eq_iff_isRoot.mpr
  exact odd_reflect_root _ _ hc (residual_degree_le n) (residual_reflect n hc)

theorem secondCorrection_identity (m : ℕ) :
    (1+X)*secondCorrection m = correction m := by
  have hq := jumpLength_two_le m
  have he : (1+X : ℤ[X]) = X - C (-1) := by simp; ring
  rw [he, secondCorrection]
  apply mul_divByMonic_eq_iff_isRoot.mpr
  have hd := correction_degree_le m
  have hr := correction_reflect m
  have hD : 2*(jumpLength m-1)-1 = 2*jumpLength m-3 := by omega
  exact odd_reflect_root _ (jumpLength m-1) (by omega)
    (by rwa [hD]) (by rwa [hD])

lemma secondResidual_degree (n : ℕ) :
    (secondResidual n).natDegree ≤ 2*center n-2 := by
  unfold secondResidual
  rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  have h := residual_degree_le n
  omega

lemma secondCorrection_degree (m : ℕ) :
    (secondCorrection m).natDegree ≤ 2*jumpLength m-4 := by
  unfold secondCorrection
  rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  have h := correction_degree_le m
  omega

lemma quotient_reflect (P Q : ℤ[X]) (d : ℕ)
    (hQ : Q.natDegree ≤ d) (h : (1+X)*Q=P)
    (hP : P.reflect (d+1)=P) : Q.reflect d=Q := by
  have hd : (1 + (X : ℤ[X])).natDegree ≤ 1 := by
    rw [add_comm, ← C_1, natDegree_X_add_C]
  have hm := reflect_mul (1 + (X : ℤ[X])) Q hd hQ
  rw [Nat.add_comm 1 d, h, hP] at hm
  have hf : (1 + (X : ℤ[X])).reflect 1 = 1+X := by
    rw [reflect_add, reflect_one, reflect_one_X]
    simp [add_comm]
  rw [hf, ← h] at hm
  exact mul_left_cancel₀ one_add_X_ne_zero hm.symm

lemma secondResidual_reflect (n : ℕ) (hc : 0 < center n) :
    (secondResidual n).reflect (2*center n-2) = secondResidual n := by
  apply quotient_reflect (residual n) _ _ (secondResidual_degree n)
    (secondResidual_identity n hc)
  rw [show 2*center n-2+1=2*center n-1 by omega]
  exact residual_reflect n hc

lemma thirdResidual_identity (n : ℕ) :
    (1+X)*thirdResidual n =
      secondResidual n - C ((-1 : ℤ)^(center n-1)*secondAmplitude n)*X^(center n-1) :=
  centeredStrip_identity _ _

/-- Exact second-quotient recurrence. No positivity or curvature assumption. -/
theorem secondResidual_recurrence (m : ℕ) (hm : 1 ≤ m) :
    secondResidual (2*m+2) =
      jump m * secondResidual (2*m) +
      (1+X)^(2*m) * (numB (m+1)).comp (X^2) +
      C ((-1 : ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m)*secondCorrection m := by
  have hc : 0 < center (2*m) := by rw [center_double]; omega
  have hn : 0 < center (2*m+2) := by
    rw [show 2*m+2=2*(m+1) by omega, center_double]; omega
  apply mul_left_cancel₀ one_add_X_ne_zero
  rw [secondResidual_identity _ hn]
  have h :
      (1+X)*(jump m*secondResidual (2*m) +
        (1+X)^(2*m)*(numB (m+1)).comp (X^2) +
        C ((-1 : ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m)*secondCorrection m) =
      jump m*((1+X)*secondResidual (2*m)) +
        (1+X)^(2*m+1)*(numB (m+1)).comp (X^2) +
        C ((-1 : ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m)*
          ((1+X)*secondCorrection m) := by
    have hpow : (1+X : ℤ[X])^(2*m+1) = (1+X)^(2*m)*(1+X) := pow_succ _ _
    rw [hpow]
    ring
  rw [h, secondResidual_identity _ hc, secondCorrection_identity]
  exact residual_recurrence m

/-- Second alternating mass recurrence. The smoothing term vanishes at -1. -/
theorem secondAmplitude_even (m : ℕ) (hm : 1 ≤ m) :
    secondAmplitude (2*m+2) =
      (jumpLength m : ℤ)*secondAmplitude (2*m) +
        amplitude (2*m)*(secondCorrection m).eval (-1) := by
  unfold secondAmplitude
  rw [secondResidual_recurrence m hm]
  have hz : (((1+X)^(2*m))*(numB (m+1)).comp (X^2) : ℤ[X]).eval (-1)=0 := by
    simp [eval_mul, eval_pow, zero_pow (show 2*m ≠ 0 by omega)]
  rw [eval_add, eval_add, hz, add_zero, eval_mul, jump_eval_neg_one]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  calc
    (jumpLength m : ℤ)*(secondResidual (2*m)).eval (-1) +
        ((-1 : ℤ)^center (2*m)*amplitude (2*m))*(-1)^center (2*m)*
          (secondCorrection m).eval (-1) =
      (jumpLength m : ℤ)*(secondResidual (2*m)).eval (-1) +
        (((-1 : ℤ)^center (2*m)*(-1)^center (2*m))*amplitude (2*m))*
          (secondCorrection m).eval (-1) := by ring
    _ = _ := by rw [sign_square, one_mul]

lemma correction_center_even_sign (m : ℕ) : (-1 : ℤ)^(jumpLength m-2) = 1 := by
  have hq := jumpLength_two_le m
  have h : (-1 : ℤ)^jumpLength m = 1 := (jumpLength_even m).neg_one_pow
  rw [show jumpLength m=jumpLength m-2+2 by omega, pow_add] at h
  norm_num at h
  exact h

/-- Exact third residual recurrence. The geometric term now has odd reflected
degree, so the upstream odd-geometric shape theorem applies to it. -/
theorem thirdResidual_recurrence (m : ℕ) (hm : 1 ≤ m) :
    thirdResidual (2*m+2) =
      jump m*thirdResidual (2*m) +
      (1+X)^(2*m-1)*(numB (m+1)).comp (X^2) +
      C ((-1 : ℤ)^(center (2*m)-1)*secondAmplitude (2*m))*
        X^(center (2*m)-1)*correction m +
      C ((-1 : ℤ)^center (2*m)*amplitude (2*m))*
        X^center (2*m)*thirdCorrection m := by
  have hc : 0 < center (2*m) := by rw [center_double]; omega
  have hn : 0 < center (2*m+2) := by
    rw [show 2*m+2=2*(m+1) by omega, center_double]; omega
  have hq := jumpLength_two_le m
  have hcenter := center_step m
  have h1 : center (2*m)-1+(jumpLength m-1)=center (2*m+2)-1 := by omega
  have h2 : center (2*m)+(jumpLength m-2)=center (2*m+2)-1 := by omega
  have hs : (-1 : ℤ)^(center (2*m+2)-1)=(-1 : ℤ)^center (2*m) := by
    rw [sign_pred _ hn, center_sign_step]
    ring
  have hp1 : (X : ℤ[X])^(center (2*m)-1)*X^(jumpLength m-1)=
      X^(center (2*m+2)-1) := by rw [← pow_add, h1]
  have hp2 : (X : ℤ[X])^center (2*m)*X^(jumpLength m-2)=
      X^(center (2*m+2)-1) := by rw [← pow_add, h2]
  let a : ℤ := (-1 : ℤ)^center (2*m)*amplitude (2*m)
  let b : ℤ := (-1 : ℤ)^(center (2*m)-1)*secondAmplitude (2*m)
  have hb : b = -((-1 : ℤ)^center (2*m)*secondAmplitude (2*m)) := by
    dsimp [b]
    rw [sign_pred _ hc]
    ring
  change thirdResidual (2*m+2) =
      jump m*thirdResidual (2*m) +
      (1+X)^(2*m-1)*(numB (m+1)).comp (X^2) +
      C b*X^(center (2*m)-1)*correction m +
      C a*X^center (2*m)*thirdCorrection m
  apply mul_left_cancel₀ one_add_X_ne_zero
  rw [thirdResidual_identity (2*m+2)]
  have he :
      (1+X)*(jump m*thirdResidual (2*m) +
        (1+X)^(2*m-1)*(numB (m+1)).comp (X^2) +
        C b*X^(center (2*m)-1)*correction m +
        C a*X^center (2*m)*thirdCorrection m) =
      jump m*((1+X)*thirdResidual (2*m)) +
        (1+X)^(2*m)*(numB (m+1)).comp (X^2) +
        C b*X^(center (2*m)-1)*((1+X)*correction m) +
        C a*X^center (2*m)*((1+X)*thirdCorrection m) := by
    have hpow : (1+X : ℤ[X])^(2*m) = (1+X)^(2*m-1)*(1+X) := by
      conv_lhs => rw [show 2*m=2*m-1+1 by omega, pow_succ]
    rw [hpow]
    ring
  rw [he, thirdResidual_identity (2*m), correction_identity]
  have ht : (1+X)*thirdCorrection m =
      secondCorrection m - C ((secondCorrection m).eval (-1))*X^(jumpLength m-2) := by
    unfold thirdCorrection
    rw [centeredStrip_identity, correction_center_even_sign, one_mul]
  rw [ht, secondResidual_recurrence m hm, secondAmplitude_even m hm, hs]
  change jump m*secondResidual (2*m)+(1+X)^(2*m)*(numB (m+1)).comp (X^2)+
      C a*X^center (2*m)*secondCorrection m -
      C ((-1 : ℤ)^center (2*m)*
        ((jumpLength m : ℤ)*secondAmplitude (2*m)+amplitude (2*m)*(secondCorrection m).eval (-1)))*
        X^(center (2*m+2)-1) =
      jump m*(secondResidual (2*m)-C b*X^(center (2*m)-1)) +
      (1+X)^(2*m)*(numB (m+1)).comp (X^2) +
      C b*X^(center (2*m)-1)*(jump m+C (jumpLength m : ℤ)*X^(jumpLength m-1)) +
      C a*X^center (2*m)*(secondCorrection m-C ((secondCorrection m).eval (-1))*X^(jumpLength m-2))
  have he1 :
      C b*X^(center (2*m)-1)*(jump m+C (jumpLength m : ℤ)*X^(jumpLength m-1)) =
      C b*X^(center (2*m)-1)*jump m+C (b*(jumpLength m : ℤ))*X^(center (2*m+2)-1) := by
    rw [mul_add, scalar_pow_mul, hp1]
  have he2 :
      C a*X^center (2*m)*(secondCorrection m-C ((secondCorrection m).eval (-1))*X^(jumpLength m-2)) =
      C a*X^center (2*m)*secondCorrection m-
        C (a*(secondCorrection m).eval (-1))*X^(center (2*m+2)-1) := by
    rw [mul_sub, scalar_pow_mul, hp2]
  rw [he1, he2, hb]
  dsimp only [a]
  simp only [map_add, map_mul, map_neg]
  ring

#print axioms secondResidual_recurrence
#print axioms secondAmplitude_even
#print axioms thirdResidual_recurrence

end Swarm.BBFM7.ThirdResidual
