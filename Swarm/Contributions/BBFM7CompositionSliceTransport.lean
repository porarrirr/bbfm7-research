import Swarm.Contributions.BBFM7CompositionSourceColumns
import Swarm.Contributions.BBFM7DirectSourceEdgeSlices

/-! Degree-specific reverse ratios, with a single fixed row 2048.
The literal composition-count factor and two adjacent reverse ratios are
transported together to the fixed row, not bounded by a common geometric
ratio. -/

open Finset
open Swarm.BBFM7.LiteralEdgeMoments
open Swarm.BBFM7.CompositionEdge (reverseRatio weight)

namespace Swarm.BBFM7.CompositionSliceTransport

set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def multi (M l : ℕ) : ℚ := M.multichoose l

lemma multi_nonneg (M l : ℕ) : 0 ≤ multi M l := by
  unfold multi
  positivity

lemma multi_step (M l : ℕ) (hM : 0 < M) :
    multi M (l+1) = ((M : ℚ)+l)/((l : ℚ)+1)*multi M l := by
  have h := Nat.add_one_mul_choose_eq (M+l-1) l
  have he : M+l-1+1 = M+l := by omega
  have he' : M+(l+1)-1 = M+l := by omega
  have hnat : M.multichoose (l+1)*(l+1) = (M+l)*M.multichoose l := by
    rw [Nat.multichoose_eq, Nat.multichoose_eq, he']
    simpa only [Nat.succ_eq_add_one, he] using h.symm
  have hq : multi M (l+1)*((l : ℚ)+1) = ((M : ℚ)+l)*multi M l := by
    unfold multi
    exact_mod_cast hnat
  have heq := (eq_div_iff (show (l : ℚ)+1 ≠ 0 by positivity)).2 hq
  rw [heq]
  ring

lemma rho_nonneg (M t : ℕ) (ht : 1 ≤ t) (h : t < 2*M) :
    0 ≤ reverseRatio M t := by
  have hm : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have htq : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hq : (t : ℚ) < 2*(M : ℚ) := by exact_mod_cast h
  unfold reverseRatio
  split_ifs
  · positivity
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))

/-- Scaling the reverse ratio by the row size makes it nonincreasing.
This stronger statement pays for the growth of the composition count. -/
lemma rho_scaled (M t : ℕ) (hM : 2048 ≤ M) (ht : 1 ≤ t) (ht' : t ≤ 100) :
    (M : ℚ)*reverseRatio M t ≤ 2048*reverseRatio 2048 t := by
  have hm : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hmq : (2048 : ℚ) ≤ M := by exact_mod_cast hM
  have htp : (0 : ℚ) ≤ t := by positivity
  have htt : (t : ℚ) ≤ 100 := by exact_mod_cast ht'
  by_cases he : t=1
  · subst t
    rw [reverseRatio, ite_eq_left rfl, mul_one_div_cancel hm.ne',
      reverseRatio, ite_eq_left rfl]
    norm_num
  · have htq : (1 : ℚ) < t := by exact_mod_cast (show 1 < t by omega)
    simp only [reverseRatio, ite_eq_right he, Nat.cast_ofNat]
    have hd0 : 0 < ((t : ℚ)-1)*(4096-(t : ℚ)) :=
      mul_pos (by linarith) (by linarith)
    have hdM : 0 < ((t : ℚ)-1)*(2*(M : ℚ)-(t : ℚ)) :=
      mul_pos (by linarith) (by linarith)
    have hlin : (M : ℚ)*(4096-(t : ℚ)) ≤ 2048*(2*(M : ℚ)-(t : ℚ)) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hmq) htp]
    calc
      _ = ((M : ℚ)*(t : ℚ)^2)/(((t : ℚ)-1)*(2*(M : ℚ)-(t : ℚ))) := by ring
      _ ≤ (2048*(t : ℚ)^2)/(((t : ℚ)-1)*(4096-(t : ℚ))) := by
        apply (div_le_div_iff₀ hdM hd0).2
        calc
          _ = ((t : ℚ)^2*((t : ℚ)-1))*((M : ℚ)*(4096-(t : ℚ))) := by ring
          _ ≤ ((t : ℚ)^2*((t : ℚ)-1))*(2048*(2*(M : ℚ)-(t : ℚ))) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
          _ = _ := by ring
      _ = _ := by ring

lemma rho_fixed (M t : ℕ) (hM : 2048 ≤ M) (ht : 1 ≤ t) (ht' : t ≤ 100) :
    reverseRatio M t ≤ reverseRatio 2048 t := by
  have hm : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hmq : (2048 : ℚ) ≤ M := by exact_mod_cast hM
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = (M : ℚ)*reverseRatio M t := by ring
    _ ≤ 2048*reverseRatio 2048 t := rho_scaled M t hM ht ht'
    _ ≤ (M : ℚ)*reverseRatio 2048 t :=
      mul_le_mul_of_nonneg_right hmq (rho_nonneg 2048 t ht (by omega))
    _ = _ := by ring

lemma multiplier_fixed (M l t v : ℕ) (hM : 2048 ≤ M)
    (ht : 1 ≤ t) (ht' : t ≤ 100) (hv : 1 ≤ v) (hv' : v ≤ 100) :
    (((M : ℚ)+l)/((l : ℚ)+1))*reverseRatio M t*reverseRatio M v ≤
      (((2048 : ℚ)+l)/((l : ℚ)+1))*reverseRatio 2048 t*reverseRatio 2048 v := by
  have htM := rho_nonneg M t ht (by omega)
  have hvM := rho_nonneg M v hv (by omega)
  have ht0 := rho_nonneg 2048 t ht (by omega)
  have hstep : ((M : ℚ)+l)*reverseRatio M t ≤
      ((2048 : ℚ)+l)*reverseRatio 2048 t := by
    have h1 := rho_scaled M t hM ht ht'
    have h2 := mul_le_mul_of_nonneg_left (rho_fixed M t hM ht ht')
      (show 0 ≤ (l : ℚ) by positivity)
    nlinarith only [h1,h2]
  have hdiv := div_le_div_of_nonneg_right hstep (show 0 ≤ (l : ℚ)+1 by positivity)
  have h1 : (((M : ℚ)+l)/((l : ℚ)+1))*reverseRatio M t ≤
      (((2048 : ℚ)+l)/((l : ℚ)+1))*reverseRatio 2048 t := by
    simpa only [div_mul_eq_mul_div] using hdiv
  exact mul_le_mul h1 (rho_fixed M v hM hv hv') hvM
    (mul_nonneg (by positivity) ht0)

/-- The exact degree-dependent leading ratio follows directly from the
verified literal gap moments, including degree one separately. -/
theorem leading_reverse (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmw : Monotone w)
    (M t : ℕ) (ht : 1 ≤ t) (htM : t < 2*M) :
    leading w M (t-1) ≤ reverseRatio M t*leading w M t := by
  have hM : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  by_cases he : t=1
  · subst t
    rw [Nat.sub_self, reverseRatio, ite_eq_left rfl]
    have h := leading_forward_zero w hmw M
    calc
      _ = (1/(M : ℚ))*((M : ℚ)*leading w M 0) := by
        field_simp [hM.ne']
      _ ≤ (1/(M : ℚ))*leading w M 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
  · have htq : (1 : ℚ) < t := by exact_mod_cast (show 1 < t by omega)
    have htMq : (t : ℚ) < 2*(M : ℚ) := by exact_mod_cast htM
    have hd : 0 < ((t : ℚ)-1)*(2*(M : ℚ)-(t : ℚ)) :=
      mul_pos (by linarith) (by linarith)
    have h := leading_forward w hw hmw M (t-1) (by omega)
    rw [show t-1+1=t by omega, Nat.cast_sub ht] at h
    push_cast at h
    have hh : ((t : ℚ)-1)*(2*(M : ℚ)-(t : ℚ))*leading w M (t-1) ≤
        (t : ℚ)^2*leading w M t := by nlinarith only [h]
    rw [reverseRatio, ite_eq_right he, div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).mpr
    simpa only [mul_comm] using hh

lemma weight_nonneg (r l : ℕ) (hr : r ≤ 100) (hl : 2*l ≤ r) :
    0 ≤ weight 2048 r l := by
  induction l with
  | zero => norm_num [weight]
  | succ l ih =>
    rw [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (ih (by omega)) (by positivity))
      (rho_nonneg 2048 (r-2*l) (by omega) (by omega)))
      (rho_nonneg 2048 (r-2*l-1) (by omega) (by omega))

/-- Uniform bound for every occupied composition slice. This replaces
#293's geometric majorant by the exact fixed-row recurrence of #297. -/
theorem composition_drop (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmw : Monotone w)
    (M r l : ℕ) (hM : 2048 ≤ M) (hr : r ≤ 100) (hl : 2*l ≤ r) :
    multi M l*leading w M (r-2*l) ≤ weight 2048 r l*leading w M r := by
  induction l with
  | zero => simp [multi,weight]
  | succ l ih =>
    let t := r-2*l
    let v := r-2*l-1
    let A := (((M : ℚ)+l)/((l : ℚ)+1))*reverseRatio M t*reverseRatio M v
    let B := (((2048 : ℚ)+l)/((l : ℚ)+1))*reverseRatio 2048 t*reverseRatio 2048 v
    have ht : 1 ≤ t := by dsimp [t]; omega
    have hv : 1 ≤ v := by dsimp [v]; omega
    have htv : v=t-1 := by rfl
    have hv' : v-1=r-2*(l+1) := by dsimp [v]; omega
    have h1 := leading_reverse w hw hmw M t ht (by dsimp [t]; omega)
    have h2 := leading_reverse w hw hmw M v hv (by dsimp [v]; omega)
    rw [← htv] at h1
    rw [hv'] at h2
    have hA : 0 ≤ A := by
      dsimp [A]
      exact mul_nonneg (mul_nonneg (by positivity)
        (rho_nonneg M t ht (by dsimp [t]; omega)))
        (rho_nonneg M v hv (by dsimp [v]; omega))
    have hB : 0 ≤ B := by
      dsimp [B]
      exact mul_nonneg (mul_nonneg (by positivity)
        (rho_nonneg 2048 t ht (by dsimp [t]; omega)))
        (rho_nonneg 2048 v hv (by dsimp [v]; omega))
    have hAB : A ≤ B :=
      multiplier_fixed M l t v hM ht (by dsimp [t]; omega) hv (by dsimp [v]; omega)
    have hL : leading w M (r-2*(l+1)) ≤
        reverseRatio M v*(reverseRatio M t*leading w M t) :=
      h2.trans (mul_le_mul_of_nonneg_left h1
        (rho_nonneg M v hv (by dsimp [v]; omega)))
    rw [multi_step M l (by omega)]
    calc
      _ ≤ (((M : ℚ)+l)/((l : ℚ)+1)*multi M l)*
          (reverseRatio M v*(reverseRatio M t*leading w M t)) :=
        mul_le_mul_of_nonneg_left hL (mul_nonneg (by positivity) (multi_nonneg _ _))
      _ = A*(multi M l*leading w M t) := by dsimp [A]; ring
      _ ≤ A*(weight 2048 r l*leading w M r) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) hA
      _ ≤ B*(weight 2048 r l*leading w M r) :=
        mul_le_mul_of_nonneg_right hAB
          (mul_nonneg (weight_nonneg r l hr (by omega)) (leading_nonneg w hw M r))
      _ = _ := by rw [weight]; dsimp [B,t,v]; ring

end Swarm.BBFM7.CompositionSliceTransport

#print axioms Swarm.BBFM7.CompositionSliceTransport.composition_drop
