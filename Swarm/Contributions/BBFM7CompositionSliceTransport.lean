import Swarm.Contributions.BBFM7CompositionSourceBound

open Finset
open Swarm.BBFM7.LiteralEdgeMoments

namespace Swarm.BBFM7.CompositionSliceTransport
set_option maxHeartbeats 6000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

local notation "ρ" => Swarm.BBFM7.CompositionEdge.reverseRatio
local notation "S" => Swarm.BBFM7.CompositionEdge.weight

lemma rho_nonneg (M t : ℕ) (hM : 2048 ≤ M) (ht : 1 ≤ t) (hT : t ≤ 100) :
    0 ≤ ρ M t := by
  unfold Swarm.BBFM7.CompositionEdge.reverseRatio
  split_ifs with h
  · positivity
  · have htq : (2:ℚ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    have hm : (2048:ℚ) ≤ M := by exact_mod_cast hM
    have hTq : (t:ℚ) ≤ 100 := by exact_mod_cast hT
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))

/-- One factor of inverse row scale is available at each positive degree. -/
theorem rho_scaled (M t : ℕ) (hM : 2048 ≤ M) (ht : 1 ≤ t) (hT : t ≤ 100) :
    (M:ℚ)*ρ M t ≤ 2048*ρ 2048 t := by
  have hm : (2048:ℚ) ≤ M := by exact_mod_cast hM
  have hm0 : 0 < (M:ℚ) := by linarith
  have htq : (t:ℚ) ≤ 100 := by exact_mod_cast hT
  by_cases h : t=1
  · subst t
    simp [Swarm.BBFM7.CompositionEdge.reverseRatio, hm0.ne']
  · have ht2 : (2:ℚ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    have hd : 0 < (t:ℚ)-1 := by linarith
    have he : 0 < 2*(M:ℚ)-t := by linarith
    have hf : 0 < (4096:ℚ)-t := by linarith
    have hcross : (M:ℚ)*(4096-t) ≤ 2048*(2*(M:ℚ)-t) := by
      nlinarith only [mul_nonneg (show 0 ≤ (M:ℚ)-2048 by linarith)
        (show 0 ≤ (t:ℚ) by positivity)]
    simp only [Swarm.BBFM7.CompositionEdge.reverseRatio]
    simp [h]
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos hd he) (mul_pos hd (by norm_num at hf ⊢; exact hf))).2
    norm_num
    calc
      _ = ((t:ℚ)^2*((t:ℚ)-1))*((M:ℚ)*(4096-t)) := by ring
      _ ≤ ((t:ℚ)^2*((t:ℚ)-1))*(2048*(2*(M:ℚ)-t)) :=
        mul_le_mul_of_nonneg_left hcross (mul_nonneg (sq_nonneg _) hd.le)
      _ = _ := by ring

lemma rho_le (M t : ℕ) (hM : 2048 ≤ M) (ht : 1 ≤ t) (hT : t ≤ 100) :
    ρ M t ≤ ρ 2048 t := by
  have hm : (2048:ℚ) ≤ M := by exact_mod_cast hM
  apply (mul_le_mul_iff_right₀ (show (0:ℚ)<2048 by norm_num)).mp
  simpa [mul_comm] using (mul_le_mul_of_nonneg_right hm (rho_nonneg M t hM ht hT)).trans
    (rho_scaled M t hM ht hT)

lemma multiplier_le (M l t : ℕ) (hM : 2048 ≤ M) (ht : 2 ≤ t) (hT : t ≤ 100) :
    (((M:ℚ)+l)/((l:ℚ)+1))*ρ M t*ρ M (t-1) ≤
    ((2048+(l:ℚ))/((l:ℚ)+1))*ρ 2048 t*ρ 2048 (t-1) := by
  have hp := rho_nonneg M t hM (by omega) hT
  have hq := rho_nonneg M (t-1) hM (by omega) (by omega)
  have hq0 := rho_nonneg 2048 (t-1) (by decide) (by omega) (by omega)
  have h1 : ((M:ℚ)+l)*ρ M t ≤ (2048+(l:ℚ))*ρ 2048 t := by
    calc
      _ = (M:ℚ)*ρ M t+(l:ℚ)*ρ M t := by ring
      _ ≤ 2048*ρ 2048 t+(l:ℚ)*ρ 2048 t :=
        add_le_add (rho_scaled M t hM (by omega) hT)
          (mul_le_mul_of_nonneg_left (rho_le M t hM (by omega) hT) (by positivity))
      _ = _ := by ring
  have h2 : (((M:ℚ)+l)/((l:ℚ)+1))*ρ M t ≤
      ((2048+(l:ℚ))/((l:ℚ)+1))*ρ 2048 t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  exact mul_le_mul h2 (rho_le M (t-1) hM (by omega) (by omega)) hq
    (mul_nonneg (by positivity) (rho_nonneg 2048 t (by decide) (by omega) hT))

/-- Descending degree uses its own exact reverse ratio, including r=1. -/
theorem reverse_at (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmw : Monotone w)
    (M t : ℕ) (hM : 2048 ≤ M) (ht : 1 ≤ t) (hT : t ≤ 100) :
    leading w M (t-1) ≤ ρ M t*leading w M t := by
  have hm : (2048:ℚ) ≤ M := by exact_mod_cast hM
  have hm0 : 0 < (M:ℚ) := by linarith
  have hTq : (t:ℚ) ≤ 100 := by exact_mod_cast hT
  by_cases h : t=1
  · subst t
    simp only [Nat.sub_self, Swarm.BBFM7.CompositionEdge.reverseRatio]
    simp
    apply (mul_le_mul_iff_right₀ hm0).mp
    calc
      _ = (M:ℚ)*leading w M 0 := by ring
      _ ≤ leading w M 1 := leading_forward_zero w hmw M
      _ = _ := by field_simp [hm0.ne']
  · have htq : (2:ℚ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    have hf := leading_forward w hw hmw M (t-1) (by omega)
    rw [show t-1+1=t by omega, Nat.cast_sub ht] at hf
    have hd : 0 < ((t:ℚ)-1)*(2*(M:ℚ)-t) := by
      exact mul_pos (by linarith) (by linarith)
    simp only [Swarm.BBFM7.CompositionEdge.reverseRatio]
    simp [h]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd).2
    ring_nf at hf
    nlinarith only [hf]

lemma multichoose_step (M l : ℕ) (hM : 2048 ≤ M) :
    (M.multichoose (l+1):ℚ) =
      (M.multichoose l:ℚ)*(((M:ℚ)+l)/((l:ℚ)+1)) := by
  have h := Nat.add_one_mul_choose_eq (M+l-1) l
  rw [show M+l-1+1=M+l by omega] at h
  have hh : ((M:ℚ) + (l:ℚ))*((M+l-1).choose l:ℚ) =
      ((M+l).choose (l+1):ℚ)*((l:ℚ)+1) := by exact_mod_cast h
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show M+(l+1)-1=M+l by omega]
  rw [← mul_div_assoc]
  apply (eq_div_iff (show (l:ℚ)+1 ≠ 0 by positivity)).2
  nlinarith only [hh]

lemma weight_nonneg (r l : ℕ) (hr : r ≤ 100) (hl : 2*l ≤ r) :
    0 ≤ S 2048 r l := by
  induction l with
  | zero => simp [Swarm.BBFM7.CompositionEdge.weight]
  | succ l ih =>
    rw [Swarm.BBFM7.CompositionEdge.weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (ih (by omega)) (by positivity))
      (rho_nonneg 2048 (r-2*l) (by decide) (by omega) (by omega)))
      (rho_nonneg 2048 (r-2*l-1) (by decide) (by omega) (by omega))

/-- Scale the multichoose increment and one reverse ratio together.
The second reverse ratio decreases separately. Induction therefore
bounds the actual unbounded source-row slice by the fixed rational weight. -/
theorem composition_slice (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) (hmw : Monotone w)
    (M r l : ℕ) (hM : 2048 ≤ M) (hr : r ≤ 100) (hl : 2*l ≤ r) :
    (M.multichoose l:ℚ)*leading w M (r-2*l) ≤
      S 2048 r l*leading w M r := by
  induction l with
  | zero => simp [Swarm.BBFM7.CompositionEdge.weight, Nat.multichoose_zero_right]
  | succ l ih =>
    let t := r-2*l
    have ht : 2 ≤ t := by dsimp [t]; omega
    have hT : t ≤ 100 := by dsimp [t]; omega
    have h1 := reverse_at w hw hmw M t hM (by omega) hT
    have h2 := reverse_at w hw hmw M (t-1) hM (by omega) (by omega)
    have hstep : leading w M (r-2*(l+1)) ≤
        ρ M t*ρ M (t-1)*leading w M t := by
      rw [show r-2*(l+1)=t-1-1 by dsimp [t]; omega]
      calc
        _ ≤ ρ M (t-1)*leading w M (t-1) := h2
        _ ≤ ρ M (t-1)*(ρ M t*leading w M t) :=
          mul_le_mul_of_nonneg_left h1 (rho_nonneg M _ hM (by omega) (by omega))
        _ = _ := by ring
    let F := (((M:ℚ)+l)/((l:ℚ)+1))*ρ M t*ρ M (t-1)
    let G := ((2048+(l:ℚ))/((l:ℚ)+1))*ρ 2048 t*ρ 2048 (t-1)
    have hF : 0 ≤ F := mul_nonneg (mul_nonneg (by positivity)
      (rho_nonneg M t hM (by omega) hT))
      (rho_nonneg M _ hM (by omega) (by omega))
    have hG : F ≤ G := multiplier_le M l t hM ht hT
    have hprev := ih (by omega)
    calc
      _ ≤ (M.multichoose (l+1):ℚ)*(ρ M t*ρ M (t-1)*leading w M t) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = F*((M.multichoose l:ℚ)*leading w M t) := by
        rw [multichoose_step M l hM]
        dsimp [F]
        ring
      _ ≤ F*(S 2048 r l*leading w M r) :=
        mul_le_mul_of_nonneg_left hprev hF
      _ ≤ G*(S 2048 r l*leading w M r) :=
        mul_le_mul_of_nonneg_right hG
          (mul_nonneg (weight_nonneg r l hr (by omega)) (leading_nonneg w hw M r))
      _ = _ := by
        rw [Swarm.BBFM7.CompositionEdge.weight]
        dsimp [G,t]
        ring

end Swarm.BBFM7.CompositionSliceTransport

#print axioms Swarm.BBFM7.CompositionSliceTransport.composition_slice
