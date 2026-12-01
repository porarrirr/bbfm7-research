import Swarm.Contributions.BBFM7JointEdgeSlices

namespace Swarm.BBFM7.JointEdgeLeading

open Finset
open Swarm.BBFM7.LiteralEdgeMoments
open Swarm.BBFM7.JointEdgeBudget
open Swarm.BBFM7.JointEdgeSlices

set_option maxHeartbeats 2000000

def R (M k : ℕ) : ℚ := (51/100)*((k : ℚ)+2)/(M : ℚ)
def T (M : ℕ) : ℚ := 2*((M : ℚ)+1)

lemma M_pos (M k : ℕ) (hM : 4*(k+2)^2 ≤ M) : 0 < M :=
  (show 0 < 4*(k+2)^2 by positivity).trans_le hM

lemma R_pos (M k : ℕ) (hM : 4*(k+2)^2 ≤ M) : 0 < R M k := by
  have hm : 0 < (M : ℚ) := by exact_mod_cast M_pos M k hM
  unfold R
  positivity

lemma T_nonneg (M : ℕ) : 0 ≤ T M := by unfold T; positivity

/-- A single uniform reverse-ratio constant follows from the literal
gap moments, rather than being an assumed coefficient envelope. -/
theorem reverse_step (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (M k j : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M) (hj : j ≤ k) :
    leading w M j ≤ R M k*leading w M (j+1) := by
  have hm : 0 < (M : ℚ) := by exact_mod_cast M_pos M k hM
  have hkq : 11 ≤ (k : ℚ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℚ) := by linarith
  have hMq : 4*((k : ℚ)+2)^2 ≤ (M : ℚ) := by exact_mod_cast hM
  have hjq : (j : ℚ) ≤ (k : ℚ) := by exact_mod_cast hj
  have hjM : j ≤ 2*M := by
    have h : (j : ℚ) ≤ 2*(M : ℚ) := by nlinarith only [hMq,hjq,hkq,sq_nonneg (k : ℚ)]
    exact_mod_cast h
  have hL := leading_nonneg w hw M (j+1)
  by_cases hzero : j=0
  · subst j
    have hp := leading_forward_zero w hmono M
    have hR : 1/(M : ℚ) ≤ R M k := by
      unfold R
      exact div_le_div_of_nonneg_right (by linarith) hm.le
    have hp' : leading w M 0*(M : ℚ) ≤ leading w M 1 := by
      simpa only [mul_comm (leading w M 0) (M : ℚ)] using hp
    have h := (le_div_iff₀ hm).2 hp'
    calc
      _ ≤ 1/(M : ℚ)*leading w M 1 := by
        have he : 1/(M : ℚ)*leading w M 1=leading w M 1/(M : ℚ) := by ring
        rw [he]
        exact h
      _ ≤ _ := mul_le_mul_of_nonneg_right hR (leading_nonneg w hw M 1)
  · have hj1 : 1 ≤ (j : ℚ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hprod : 0 ≤ ((k : ℚ)-(j : ℚ))*((k : ℚ)*(j : ℚ)-1) := by
      apply mul_nonneg (sub_nonneg.mpr hjq)
      nlinarith only [mul_nonneg (show 0 ≤ (k : ℚ) by linarith)
        (sub_nonneg.mpr hj1),hkq]
    have hrat : ((j : ℚ)+1)^2 ≤ ((k : ℚ)+2+1/(k : ℚ))*(j : ℚ) := by
      apply (mul_le_mul_iff_left₀ hk0).mp
      have he : (((k : ℚ)+2+1/(k : ℚ))*(j : ℚ))*(k : ℚ) =
          ((k : ℚ)*((k : ℚ)+2)+1)*(j : ℚ) := by
        field_simp [hk0.ne']
      rw [he]
      nlinarith only [hprod]
    have hinv : 1/(k : ℚ) ≤ ((k : ℚ)+2)/100 := by
      apply (div_le_iff₀ hk0).2
      nlinarith only [hkq,mul_nonneg (show 0 ≤ (k : ℚ)-11 by linarith)
        (show 0 ≤ (k : ℚ)+13 by linarith)]
    have hrat' : ((j : ℚ)+1)^2 ≤ (101/100)*((k : ℚ)+2)*(j : ℚ) := by
      have h := mul_le_mul_of_nonneg_right
        (show (k : ℚ)+2+1/(k : ℚ) ≤ (101/100)*((k : ℚ)+2) by linarith)
        (show 0 ≤ (j : ℚ) by linarith)
      exact hrat.trans h
    have hcut : 104*((j : ℚ)+1) ≤ 2*(M : ℚ) := by
      have h := mul_nonneg (show 0 ≤ (k : ℚ)-11 by linarith)
        (show 0 ≤ (k : ℚ)+2 by linarith)
      nlinarith only [h,hMq,hjq]
    have hd : (103/104)*(2*(M : ℚ)) ≤ 2*(M : ℚ)-(j : ℚ)-1 := by linarith
    have hD : 0 < (j : ℚ)*(2*(M : ℚ)-(j : ℚ)-1) := by
      apply mul_pos (by linarith)
      nlinarith only [hd,hm]
    have hR := R_pos M k hM
    have hscale : (101/100)*((k : ℚ)+2) ≤ R M k*(2*(M : ℚ)-(j : ℚ)-1) := by
      calc
        _ ≤ R M k*((103/104)*(2*(M : ℚ))) := by
          unfold R
          apply (mul_le_mul_iff_left₀ hm).mp
          have he : ((51/100)*((k : ℚ)+2)/(M : ℚ)*
              ((103/104)*(2*(M : ℚ))))*(M : ℚ) =
              ((51/100)*(103/104)*2)*((k : ℚ)+2)*(M : ℚ) := by
            field_simp [hm.ne']
          rw [he]
          have hcoef : (101/100 : ℚ) ≤ (51/100)*(103/104)*2 := by norm_num
          have hp := mul_le_mul_of_nonneg_right hcoef
            (show 0 ≤ ((k : ℚ)+2)*(M : ℚ) by positivity)
          nlinarith only [hp]
        _ ≤ _ := mul_le_mul_of_nonneg_left hd hR.le
    have hs : ((j : ℚ)+1)^2 ≤ R M k*((j : ℚ)*(2*(M : ℚ)-(j : ℚ)-1)) := by
      have h := mul_le_mul_of_nonneg_right hscale (show 0 ≤ (j : ℚ) by linarith)
      calc
        _ ≤ (101/100)*((k : ℚ)+2)*(j : ℚ) := hrat'
        _ ≤ _ := by nlinarith only [h]
    have hF := leading_forward w hw hmono M j hjM
    apply (mul_le_mul_iff_right₀ hD).mp
    calc
      _ ≤ ((j : ℚ)+1)^2*leading w M (j+1) := by nlinarith only [hF]
      _ ≤ (R M k*((j : ℚ)*(2*(M : ℚ)-(j : ℚ)-1)))*leading w M (j+1) :=
        mul_le_mul_of_nonneg_right hs hL
      _ = _ := by ring

lemma reverse_drop (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (M k r d : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M)
    (hr : r ≤ k+1) (hd : d ≤ r) :
    leading w M (r-d) ≤ (R M k)^d*leading w M r := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : d ≤ r := by omega
    have hj : r-(d+1) ≤ k := by omega
    have hs := reverse_step w hw hmono M k (r-(d+1)) hk hM hj
    rw [show r-(d+1)+1=r-d by omega] at hs
    calc
      _ ≤ R M k*leading w M (r-d) := hs
      _ ≤ R M k*((R M k)^d*leading w M r) :=
        mul_le_mul_of_nonneg_left (ih hd') (R_pos M k hM).le
      _ = _ := by rw [pow_succ]; ring

/-- The literal power envelope (2m)^l and the reverse ratio give
Y=2/15; the small-k endpoint is included. -/
theorem geometric_ratio (M k : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M) :
    T M*(R M k)^2 ≤ Y := by
  have hkq : 11 ≤ (k : ℚ) := by exact_mod_cast hk
  have hm : 0 < (M : ℚ) := by exact_mod_cast M_pos M k hM
  have hMq : 4*((k : ℚ)+2)^2 ≤ (M : ℚ) := by exact_mod_cast hM
  have hm676 : 676 ≤ (M : ℚ) := by
    nlinarith only [hMq,mul_nonneg (show 0 ≤ (k : ℚ)-11 by linarith)
      (show 0 ≤ (k : ℚ)+15 by linarith)]
  have hsmall : ((k : ℚ)+2)^2 ≤ (M : ℚ)/4 := by linarith
  have hratio : ((M : ℚ)+1)/(M : ℚ) ≤ 677/676 := by
    apply (div_le_iff₀ hm).2
    linarith
  have he : T M*(R M k)^2 =
      2*(51/100)^2*((k : ℚ)+2)^2/(M : ℚ)*(((M : ℚ)+1)/(M : ℚ)) := by
    unfold T R
    field_simp [hm.ne']
  have hf : 2*(51/100)^2*((k : ℚ)+2)^2/(M : ℚ) ≤
      (51/100)^2/2 := by
    apply (div_le_iff₀ hm).2
    have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (2:ℚ)*(51/100)^2 by norm_num)
    nlinarith only [hh]
  rw [he]
  calc
    _ ≤ ((51/100)^2/2)*(677/676) :=
      mul_le_mul hf hratio (by positivity) (by norm_num)
    _ ≤ Y := by norm_num [Y]

theorem slice_leading_domination (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s)
    (hmono : Monotone w) (M k r l : ℕ) (hk : 11 ≤ k)
    (hM : 4*(k+2)^2 ≤ M) (hr : r ≤ k+1) (hl : 2*l ≤ r) :
    (T M)^l*leading w M (r-2*l) ≤ Y^l*leading w M r := by
  have h := reverse_drop w hw hmono M k r (2*l) hk hM hr hl
  calc
    _ ≤ (T M)^l*((R M k)^(2*l)*leading w M r) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg (T_nonneg M) _)
    _ = (T M*(R M k)^2)^l*leading w M r := by
      rw [pow_mul,mul_pow]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (T_nonneg M) (sq_nonneg _))
          (geometric_ratio M k hk hM) l) (leading_nonneg w hw M r)

end Swarm.BBFM7.JointEdgeLeading

#print axioms Swarm.BBFM7.JointEdgeLeading.slice_leading_domination
