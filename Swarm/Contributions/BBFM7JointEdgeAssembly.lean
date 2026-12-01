import Swarm.Contributions.BBFM7JointEdgeLeading

namespace Swarm.BBFM7.JointEdgeAssembly

open Finset
open Swarm.BBFM7.LiteralEdgeMoments
open Swarm.BBFM7.JointEdgeBudget
open Swarm.BBFM7.JointEdgeSlices
open Swarm.BBFM7.JointEdgeLeading

set_option maxHeartbeats 2000000

/-- The precise existing source block bounds of #86. They are not
assumptions about moments, log-concavity or the previous source rows. -/
structure BlockEnvelope (M : ℕ) (w : ℕ → ℚ) (H : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ s l, 0 ≤ H s l
  zero : ∀ s, H s 0 = w s
  upper : ∀ s ≤ M, ∀ l, H s l ≤ (T M)^l*w s

lemma slice_zero (M r : ℕ) (w : ℕ → ℚ) (H : ℕ → ℕ → ℚ)
    (env : BlockEnvelope M w H) :
    slice H M r 0=leading w M r := by
  simp [slice,leading,psum,mass,env.zero]

lemma coeff_nonneg (M r : ℕ) (H : ℕ → ℕ → ℚ) (hn : ∀ s l, 0 ≤ H s l) :
    0 ≤ coeff H M r := by
  unfold coeff
  exact sum_nonneg fun l _ => slice_nonneg H hn M r l

lemma slice_upper (M r l : ℕ) (w : ℕ → ℚ) (H : ℕ → ℕ → ℚ)
    (env : BlockEnvelope M w H) :
    slice H M r l ≤ (T M)^l*leading w M (r-2*l) := by
  unfold slice leading psum
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  have hsm : s ≤ M := by have := mem_range.mp hs; omega
  calc
    _ ≤ ((T M)^l*w s)*C (2*s) (r-2*l) :=
      mul_le_mul_of_nonneg_right (env.upper s hsm l) (C_nonneg _ _)
    _ = _ := by unfold mass; ring

theorem coefficient_envelope (M k r : ℕ) (hk : 11 ≤ k)
    (hM : 4*(k+2)^2 ≤ M) (hr : r ≤ k+1)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H) :
    leading w M r ≤ coeff H M r ∧ (1-Y)*coeff H M r ≤ leading w M r := by
  constructor
  · rw [← slice_zero M r w H env]
    unfold coeff
    exact single_le_sum (fun l _ => slice_nonneg H env.nonneg M r l)
      (show 0 ∈ range (r/2+1) by simp)
  · have hsum : coeff H M r ≤ leading w M r*rsum (fun l => Y^l) (r/2+1) := by
      unfold coeff
      rw [rsum_eq,mul_sum]
      apply sum_le_sum
      intro l hl
      have hl' : 2*l ≤ r := by have := mem_range.mp hl; omega
      calc
        _ ≤ (T M)^l*leading w M (r-2*l) := slice_upper M r l w H env
        _ ≤ Y^l*leading w M r :=
          slice_leading_domination w hw hmono M k r l hk hM hr hl'
        _ = _ := by ring
    calc
      _ ≤ (1-Y)*(leading w M r*rsum (fun l => Y^l) (r/2+1)) :=
        mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr Y_lt_one.le)
      _ = leading w M r*((1-Y)*rsum (fun l => Y^l) (r/2+1)) := by ring
      _ = leading w M r*(1-Y^(r/2+1)) := by rw [geom]
      _ ≤ leading w M r*1 := mul_le_mul_of_nonneg_left
        (sub_le_self _ (Ypow_nonneg _)) (leading_nonneg w hw M r)
      _ = _ := by ring

lemma occupied_sum_eq (M k : ℕ) (H : ℕ → ℕ → ℚ)
    (hM : 0 < M) (hk : 1 ≤ k) :
    (2*(M : ℚ)/(k : ℚ))*joint H M k 1 =
      ∑ l ∈ range (count k), slice H M k l := by
  unfold joint
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  have hl' : 2*l+1 ≤ k := by
    have h := mem_range.mp hl
    unfold count at h
    omega
  unfold slice
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [(degree_step k l hl').1,occupied_step M k l s hM hl',pow_one]
  ring

lemma leading_upper_step (M j : ℕ) (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) :
    leading w M (j+1) ≤ (2*(M : ℚ)/((j : ℚ)+1))*leading w M j := by
  have hs := leading_step w M j
  have h1 : 0 ≤ mom1 (mass w j) M := by
    unfold mom1
    apply sum_nonneg
    intro s hs
    have h : (s : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast (show s ≤ M by have := mem_range.mp hs; omega)
    exact mul_nonneg (sub_nonneg.mpr h) (mass_nonneg w hw j s)
  have h2 := mul_nonneg (show 0 ≤ (j : ℚ) by positivity) (leading_nonneg w hw M j)
  apply (mul_le_mul_iff_right₀ (show 0 < (j : ℚ)+1 by positivity)).mp
  calc
    _ ≤ 2*(M : ℚ)*leading w M j := by nlinarith only [hs,h1,h2]
    _ = _ := by field_simp <;> ring

lemma mean_factor_nonneg (k : ℕ) (hk : 11 ≤ k) :
    0 ≤ 1-9/(8*(k : ℚ)) := by
  have hkq : 11 ≤ (k : ℚ) := by exact_mod_cast hk
  have hp : 0 < 8*(k : ℚ) := by positivity
  have h : (9:ℚ)/(8*(k : ℚ)) ≤ 1 := by
    apply (div_le_iff₀ hp).2
    linarith
  linarith

lemma leading_middle_lower (M k : ℕ) (hk : 11 ≤ k)
    (hM : 4*(k+2)^2 ≤ M)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w) :
    (2*(M : ℚ)/(k : ℚ))*(1-9/(8*(k : ℚ)))*leading w M (k-1) ≤
      leading w M k := by
  have hkq : 11 ≤ (k : ℚ) := by exact_mod_cast hk
  have hp : 0 < (k : ℚ) := by linarith
  have hMq : 4*((k : ℚ)+2)^2 ≤ (M : ℚ) := by exact_mod_cast hM
  have hj : k-1 ≤ 2*M := by
    have h : (k : ℚ) ≤ 2*(M : ℚ) := by nlinarith only [hMq,hkq,sq_nonneg (k : ℚ)]
    have h' : k ≤ 2*M := by exact_mod_cast h
    omega
  have hf := leading_forward w hw hmono M (k-1) hj
  rw [show k-1+1=k by omega, Nat.cast_sub (show 1 ≤ k by omega)] at hf
  push_cast at hf
  have hf' : ((k : ℚ)-1)*(2*(M : ℚ)-(k : ℚ))*leading w M (k-1) ≤
      (k : ℚ)^2*leading w M k := by nlinarith only [hf]
  have hc : (2*(M : ℚ))*((k : ℚ)-9/8) ≤
      ((k : ℚ)-1)*(2*(M : ℚ)-(k : ℚ)) := by nlinarith only [hMq,hkq]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  calc
    _ = (2*(M : ℚ))*((k : ℚ)-9/8)*leading w M (k-1) := by
      field_simp [hp.ne'] <;> ring
    _ ≤ ((k : ℚ)-1)*(2*(M : ℚ)-(k : ℚ))*leading w M (k-1) :=
      mul_le_mul_of_nonneg_right hc (leading_nonneg w hw M (k-1))
    _ ≤ _ := hf'

/-- The occupied first moment has the positive lower bound used by
the explicit scalar variance budget. -/
theorem joint_mean_lower (M k : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H) :
    meanLower k*coeff H M (k-1) ≤ joint H M k 1 := by
  have hMp := M_pos M k hM
  have hm : 0 < (M : ℚ) := by exact_mod_cast hMp
  have hkp : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 < 2*(M : ℚ)/(k : ℚ) := by positivity
  have hcoeff := (coefficient_envelope M k (k-1) hk hM (by omega) w hw hmono H env).2
  have hfactor := mean_factor_nonneg k hk
  have hsingle :
      leading w M k ≤ ∑ l ∈ range (count k), slice H M k l := by
    rw [← slice_zero M k w H env]
    exact single_le_sum (fun l _ => slice_nonneg H env.nonneg M k l)
      (show 0 ∈ range (count k) by simp [count])
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    _ = (2*(M : ℚ)/(k : ℚ))*(1-9/(8*(k : ℚ)))*
        ((1-Y)*coeff H M (k-1)) := by unfold meanLower; ring
    _ ≤ (2*(M : ℚ)/(k : ℚ))*(1-9/(8*(k : ℚ)))*leading w M (k-1) :=
      mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hs.le hfactor)
    _ ≤ leading w M k := leading_middle_lower M k hk hM w hw hmono
    _ ≤ ∑ l ∈ range (count k), slice H M k l := hsingle
    _ = _ := (occupied_sum_eq M k H hMp (by omega)).symm

lemma scaledTerm_nonneg (k l : ℕ) (hl : 2*l+1 ≤ k) : 0 ≤ scaledTerm k l := by
  have hp := gap_pos k l hl
  unfold scaledTerm
  positivity

/-- Sum the actual occupied-slice moment inequalities; the geometric
domination is a theorem, not an extra hypothesis. -/
theorem joint_error_bound (M k : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H) :
    error H M k ≤ coeff H M (k-1)*varianceBudget k := by
  have hkp : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hL := (coefficient_envelope M k (k-1) hk hM (by omega) w hw hmono H env).1
  unfold error
  calc
    _ ≤ ∑ l ∈ range (count k), Y^l*leading w M (k-1)*
        (scaledTerm k l/(k : ℚ)^2) := by
      apply sum_le_sum
      intro l hl
      have hl' : 2*l+1 ≤ k := by
        have h := mem_range.mp hl
        unfold count at h
        omega
      have hs := slice_error_bound M k l (by omega) hl' hM w
        (fun s => H s l) hw hmono ((T M)^l)
        (pow_nonneg (T_nonneg M) _) (fun s hs => env.upper s hs l)
      have hd := slice_leading_domination w hw hmono M k (k-1) l hk hM
        (by omega) (by omega)
      unfold degree at hs
      exact hs.trans (mul_le_mul_of_nonneg_right hd
        (div_nonneg (scaledTerm_nonneg k l hl') (sq_nonneg _)))
    _ ≤ ∑ l ∈ range (count k), Y^l*coeff H M (k-1)*
        (scaledTerm k l/(k : ℚ)^2) := by
      apply sum_le_sum
      intro l hl
      have hl' : 2*l+1 ≤ k := by
        have h := mem_range.mp hl
        unfold count at h
        omega
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (Ypow_nonneg _))
        (div_nonneg (scaledTerm_nonneg k l hl') (sq_nonneg _))
    _ = _ := by
      unfold varianceBudget scaledVar
      rw [rsum_eq,mul_div_assoc,Finset.sum_div,mul_sum]
      apply sum_congr rfl
      intro l _
      ring

/-- At k+1 only one new slice exists. Its actual weight pays less than
the full geometric tail used by the scalar budget. -/
theorem parity_boundary_bound (M k : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H) :
    slice H M (k+1) (count k) ≤
      (2*(M : ℚ)/(k : ℚ))^2*coeff H M (k-1)*boundary k := by
  let S := 2*(M : ℚ)/(k : ℚ)
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hMq : 0 < (M : ℚ) := by exact_mod_cast M_pos M k hM
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have he : count k=(k+1)/2 := by unfold count; omega
  have hs := leading_upper_step M (k-1) w hw
  rw [show k-1+1=k by omega, Nat.cast_sub (show 1 ≤ k by omega)] at hs
  have hs' : leading w M k ≤ S*leading w M (k-1) := by
    convert hs using 1 <;> dsimp [S] <;> ring
  have ht := leading_upper_step M k w hw
  have hscale : 2*(M : ℚ)/((k : ℚ)+1) ≤ S := by
    dsimp [S]
    apply (div_le_div_iff₀ (by positivity) hkq).2
    nlinarith only [hMq.le]
  have hL := (coefficient_envelope M k (k-1) hk hM (by omega) w hw hmono H env).1
  have hnext : leading w M (k+1) ≤ S^2*coeff H M (k-1) := by
    calc
      _ ≤ (2*(M : ℚ)/((k : ℚ)+1))*leading w M k := ht
      _ ≤ S*leading w M k := mul_le_mul_of_nonneg_right hscale (leading_nonneg w hw M k)
      _ ≤ S*(S*leading w M (k-1)) := mul_le_mul_of_nonneg_left hs' hS
      _ = S^2*leading w M (k-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
  have hB : Y^(count k) ≤ boundary k := by
    rw [he]
    unfold boundary
    apply (le_div_iff₀ (sub_pos.mpr Y_lt_one)).2
    nlinarith only [mul_nonneg (Ypow_nonneg ((k+1)/2)) Y_pos.le]
  calc
    _ ≤ (T M)^(count k)*leading w M (k+1-2*count k) :=
      slice_upper M (k+1) (count k) w H env
    _ ≤ Y^(count k)*leading w M (k+1) :=
      slice_leading_domination w hw hmono M k (k+1) (count k) hk hM le_rfl
        (by rw [he]; omega)
    _ ≤ Y^(count k)*(S^2*coeff H M (k-1)) :=
      mul_le_mul_of_nonneg_left hnext (Ypow_nonneg _)
    _ = (S^2*coeff H M (k-1))*Y^(count k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB
      (mul_nonneg (sq_nonneg _) (coeff_nonneg M (k-1) H env.nonneg))

/-- Full joint ratio argument for the exact positive block sum.
All probabilistic and scalar premises of #158 are discharged above;
the only inputs are the existing source block bounds. -/
theorem edge_margin_of_budget (M k : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmono : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H)
    (eta : ℚ) (heta : eta ≤ 1) (hpay : pays k eta) :
    ((k : ℚ)+1)*coeff H M (k-1)*coeff H M (k+1) ≤
      ((k : ℚ)+1-eta)*(coeff H M k)^2 := by
  let A := coeff H M (k-1)
  let B := coeff H M k
  let D := coeff H M (k+1)
  let J := joint H M k 1
  let J2 := joint H M k 2
  let S := 2*(M : ℚ)/(k : ℚ)
  let W := varianceBudget k
  let Q := boundary k
  let m := meanLower k
  have hA : 0 ≤ A := coeff_nonneg M (k-1) H env.nonneg
  have hB : 0 ≤ B := coeff_nonneg M k H env.nonneg
  have hMq : 0 < (M : ℚ) := by exact_mod_cast M_pos M k hM
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hm : 0 ≤ m := mul_nonneg (sub_nonneg.mpr Y_lt_one.le) (mean_factor_nonneg k hk)
  have hmean : m*A ≤ J := joint_mean_lower M k hk hM w hw hmono H env
  have hJ : 0 ≤ J := (mul_nonneg hm hA).trans hmean
  have hJsq : m^2*A^2 ≤ J^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmean)
      (show 0 ≤ J+m*A from add_nonneg hJ (mul_nonneg hm hA))]
  have hvar : A*J2-J^2 ≤ A^2*W := by
    calc
      _ ≤ A*error H M k := centered_payment H M k
      _ ≤ A*(A*W) := mul_le_mul_of_nonneg_left
        (joint_error_bound M k hk hM w hw hmono H env) hA
      _ = _ := by ring
  have hmid : S*J ≤ B := middle_bound H env.nonneg M k (M_pos M k hM) (by omega)
  have hnext : D ≤ S^2*((k : ℚ)/((k : ℚ)+1))*J2+S^2*A*Q := by
    exact (next_bound H env.nonneg M k (M_pos M k hM) (by omega)).trans
      (add_le_add_right (parity_boundary_bound M k hk hM w hw hmono H env) _)
  have hpay' : (k : ℚ)*W+((k : ℚ)+1)*Q ≤ (1-eta)*m^2 := hpay
  have hbudget : (k : ℚ)*(A*J2-J^2)+((k : ℚ)+1)*A^2*Q ≤ (1-eta)*J^2 := by
    calc
      _ ≤ (k : ℚ)*(A^2*W)+((k : ℚ)+1)*A^2*Q :=
        add_le_add_left (mul_le_mul_of_nonneg_left hvar hkq.le) _
      _ = A^2*((k : ℚ)*W+((k : ℚ)+1)*Q) := by ring
      _ ≤ A^2*((1-eta)*m^2) := mul_le_mul_of_nonneg_left hpay' (sq_nonneg _)
      _ = (1-eta)*(m^2*A^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJsq (sub_nonneg.mpr heta)
  have hmain : (k : ℚ)*A*J2+((k : ℚ)+1)*A^2*Q ≤
      ((k : ℚ)+1-eta)*J^2 := by nlinarith only [hbudget]
  have hsq : (S*J)^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmid)
      (add_nonneg hB (mul_nonneg hS hJ))]
  have hcoef : 0 ≤ (k : ℚ)+1-eta := by linarith
  change ((k : ℚ)+1)*A*D ≤ ((k : ℚ)+1-eta)*B^2
  calc
    _ ≤ (((k : ℚ)+1)*A)*(S^2*((k : ℚ)/((k : ℚ)+1))*J2+S^2*A*Q) :=
      mul_le_mul_of_nonneg_left hnext (mul_nonneg (by positivity) hA)
    _ = S^2*((k : ℚ)*A*J2+((k : ℚ)+1)*A^2*Q) := by field_simp <;> ring
    _ ≤ S^2*(((k : ℚ)+1-eta)*J^2) := mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = ((k : ℚ)+1-eta)*(S*J)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hcoef

theorem literal_edge_margin (M k : ℕ) (hk : 11 ≤ k) (hM : 4*(k+2)^2 ≤ M)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M sourceWeight H) :
    ((k : ℚ)+1)*coeff H M (k-1)*coeff H M (k+1) ≤
      ((k : ℚ)+1-1/32)*(coeff H M k)^2 :=
  edge_margin_of_budget M k hk hM sourceWeight sourceWeight_nonneg
    sourceWeight_mono H env (1/32) (by norm_num) (pays_from_eleven k hk)

theorem literal_edge_margin_from_twelve (M k : ℕ) (hk : 12 ≤ k)
    (hM : 4*(k+2)^2 ≤ M)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M sourceWeight H) :
    ((k : ℚ)+1)*coeff H M (k-1)*coeff H M (k+1) ≤
      ((k : ℚ)+1-1/4)*(coeff H M k)^2 :=
  edge_margin_of_budget M k (by omega) hM sourceWeight sourceWeight_nonneg
    sourceWeight_mono H env (1/4) (by norm_num) (pays_from_twelve k hk)

end Swarm.BBFM7.JointEdgeAssembly

#print axioms Swarm.BBFM7.JointEdgeAssembly.literal_edge_margin
#print axioms Swarm.BBFM7.JointEdgeAssembly.literal_edge_margin_from_twelve
