import Swarm.Contributions.BBFM7CompositionSliceTransport

open Finset
open Swarm.BBFM7.LiteralEdgeMoments
open Swarm.BBFM7.DirectSourceEdgeBudget
open Swarm.BBFM7.DirectSourceEdgeSlices
open Swarm.BBFM7.CompositionSliceTransport
open Swarm.BBFM7.DirectSourceEdge (w w_nonneg w_mono H)
open Swarm.BBFM7.CompositionSourceBound
open Swarm.BBFM7.UniformEdge (tailHalf)

namespace Swarm.BBFM7.CompositionJointTransport
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false


/-- Remove the common finite-row binomial drift before taking a square. -/
def rowCenter (M k : ℕ) : ℚ := 1-((k:ℚ)-1)/(2*(M:ℚ))

def centerTerm (k l : ℕ) : ℚ :=
  ((2*(l:ℚ)*(1+1/4096))^2+
    2*(k:ℚ)^2/(gap k l*(gap k l+1)))/(gap k l)^2

def centerBudget (k : ℕ) : ℚ :=
  Swarm.BBFM7.CompositionEdge.rsum
    (fun l => Swarm.BBFM7.CompositionEdge.weight 2048 (k-1) l * centerTerm k l)
    (count k)

def CenterCertificate (k : ℕ) : Prop :=
  0 < Swarm.BBFM7.CompositionEdge.meanLower 2048 k ∧
  (k:ℚ)*centerBudget k+((k:ℚ)+1)*Swarm.BBFM7.CompositionEdge.boundary 2048 k ≤
    (4/5)*(Swarm.BBFM7.CompositionEdge.meanLower 2048 k)^2

instance (k : ℕ) : Decidable (CenterCertificate k) := by
  unfold CenterCertificate
  infer_instance

set_option maxHeartbeats 0 in
theorem fixed_centered (k : ℕ) (hk : 4 ≤ k) (hK : k ≤ 99) :
    CenterCertificate k := by
  interval_cases k <;> decide +kernel

/-- Exact cancellation, including every occupied parity slice. -/
theorem centered_ratio (M k l s : ℕ) (hM : 0 < M) (hl : 2*l+1 ≤ k) :
    u M k l s-rowCenter M k =
      (2*(l:ℚ)*(1+1/(2*(M:ℚ))) -
        (k:ℚ)*(((M:ℚ)-s)/(M:ℚ)))/gap k l := by
  have hm : (M:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hg := (gap_pos k l hl).ne'
  have hr : (degree k l : ℚ) = gap k l-1 := by
    linarith only [gap_degree k l hl]
  unfold u rowCenter
  rw [hr]
  unfold gap at hg ⊢
  field_simp [hm,hg] <;> ring

lemma centerTerm_nonneg (k l : ℕ) (hl : 2*l+1 ≤ k) :
    0 ≤ centerTerm k l := by
  have hg := gap_pos k l hl
  unfold centerTerm
  positivity

/-- Only the second gap moment is needed after exact centering.
The former deterministic drift-square and mixed drift costs disappear. -/
theorem slice_centered_bound99 (M k l : ℕ) (hl : 2*l+1 ≤ k)
    (hM : 2048 ≤ M) (hk' : k ≤ 99)
    (w H : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hwmono : Monotone w)
    (T : ℚ) (hT : 0 ≤ T) (hH : ∀ s ≤ M, H s ≤ T*w s) :
    (∑ s ∈ range (M+1),
      H s*C (2*s) (degree k l)*(u M k l s-rowCenter M k)^2) ≤
      T*leading w M (degree k l)*centerTerm k l := by
  let r := degree k l
  let h := gap k l
  let L := leading w M r
  let D : ℕ → ℚ := fun s => ((M:ℚ)-s)/(M:ℚ)
  let Z : ℚ := 2*(l:ℚ)*(1+1/(2*(M:ℚ)))
  let Z0 : ℚ := 2*(l:ℚ)*(1+1/4096)
  have hm : 0 < (M:ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hmq : (2048:ℚ) ≤ M := by exact_mod_cast hM
  have hh : 0 < h := gap_pos k l hl
  have hrh : h=(r:ℚ)+1 := gap_degree k l hl
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hZZ : Z ≤ Z0 := by
    dsimp [Z,Z0]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_left
    apply (div_le_div_iff₀ (show 0 < 2*(M:ℚ) by positivity)
      (show 0 < (4096:ℚ) by norm_num)).2
    linarith
  have hZsq : Z^2 ≤ Z0^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hZZ)
      (show 0 ≤ Z0+Z from add_nonneg (hZ.trans hZZ) hZ)]
  have hpoint : ∀ s ∈ range (M+1),
      (u M k l s-rowCenter M k)^2 ≤ (Z0^2+(k:ℚ)^2*D s^2)/h^2 := by
    intro s hs
    have hsM : s ≤ M := by have := mem_range.mp hs; omega
    have hsMq : (s:ℚ) ≤ M := by exact_mod_cast hsM
    have hD : 0 ≤ D s := by
      dsimp [D]
      exact div_nonneg (sub_nonneg.mpr hsMq) hm.le
    have he : u M k l s-rowCenter M k = (Z-(k:ℚ)*D s)/h :=
      centered_ratio M k l s (by omega) hl
    rw [he,div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    nlinarith only [hZsq,mul_nonneg hZ (mul_nonneg (show 0 ≤ (k:ℚ) by positivity) hD)]
  have hrM : r ≤ 2*M := by dsimp [r,degree]; omega
  have hm2 : mom2 (mass w r) M/(M:ℚ)^2 ≤ 2*L/(h*(h+1)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [hrh]
    have hx := second_bound w hw hwmono M r hrM
    dsimp [L]
    nlinarith only [hx]
  have hsum :
      (∑ s ∈ range (M+1), mass w r s*((Z0^2+(k:ℚ)^2*D s^2)/h^2)) =
        (Z0^2/h^2)*L+((k:ℚ)^2/h^2)*(mom2 (mass w r) M/(M:ℚ)^2) := by
    dsimp [L,leading,psum,mom2,D]
    rw [mul_sum, Finset.sum_div, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    ring
  calc
    _ ≤ ∑ s ∈ range (M+1), (T*mass w r s)*((Z0^2+(k:ℚ)^2*D s^2)/h^2) := by
      apply sum_le_sum
      intro s hs
      have hsM : s ≤ M := by have := mem_range.mp hs; omega
      have hdom : H s*C (2*s) r ≤ T*mass w r s := by
        unfold mass
        calc
          _ ≤ (T*w s)*C (2*s) r := mul_le_mul_of_nonneg_right (hH s hsM) (C_nonneg _ _)
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right hdom (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hpoint s hs) (mul_nonneg hT (mass_nonneg w hw r s)))
    _ = T*(∑ s ∈ range (M+1), mass w r s*((Z0^2+(k:ℚ)^2*D s^2)/h^2)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ = T*((Z0^2/h^2)*L+((k:ℚ)^2/h^2)*(mom2 (mass w r) M/(M:ℚ)^2)) := by rw [hsum]
    _ ≤ T*((Z0^2/h^2)*L+((k:ℚ)^2/h^2)*(2*L/(h*(h+1)))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hm2 (by positivity)) _) hT
    _ = _ := by dsimp [centerTerm,Z0,h,L]; ring

def centeredError (H : ℕ → ℕ → ℚ) (M k : ℕ) : ℚ :=
  ∑ l ∈ range (count k), ∑ s ∈ range (M+1),
    H s l*C (2*s) (degree k l)*(u M k l s-rowCenter M k)^2

lemma centered_error_identity (H : ℕ → ℕ → ℚ) (M k : ℕ) :
    centeredError H M k = joint H M k 2 -
      (2*rowCenter M k)*joint H M k 1 +
        (rowCenter M k)^2*coeff H M (k-1) := by
  rw [← joint_zero H M k]
  unfold centeredError joint
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  ring

theorem row_centered_payment (H : ℕ → ℕ → ℚ) (M k : ℕ) :
    coeff H M (k-1)*joint H M k 2-(joint H M k 1)^2 ≤
      coeff H M (k-1)*centeredError H M k := by
  rw [centered_error_identity]
  nlinarith only [sq_nonneg (joint H M k 1-rowCenter M k*coeff H M (k-1))]

local notation "S" => Swarm.BBFM7.CompositionEdge.weight
local notation "A" => Swarm.BBFM7.CompositionEdge.meanLower
local notation "W" => Swarm.BBFM7.CompositionEdge.varianceBudget
local notation "B" => Swarm.BBFM7.CompositionEdge.boundary

lemma H_nn (M s l : ℕ) : 0 ≤ H M s l :=
  (Swarm.BBFM7.DirectSourceEdge.envelope M).nonneg s l

lemma H_cap (M s l : ℕ) (hs : s ≤ M) :
    H M s l ≤ (M.multichoose l:ℚ)*w s := by
  unfold H w
  have hh := halfBlock_multichoose M s l hs
  have hq : (((tailHalf M s * numB s).coeff l : ℤ):ℚ) ≤
      (BinaryResearch.b s:ℚ)*(M.multichoose l:ℚ) := by exact_mod_cast hh
  simpa only [mul_comm] using hq

lemma L_le_coeff (M r : ℕ) : leading w M r ≤ coeff (H M) M r := by
  rw [← Swarm.BBFM7.DirectSourceEdgeAssembly.slice_zero M r w (H M)
    (Swarm.BBFM7.DirectSourceEdge.envelope M)]
  unfold coeff
  exact single_le_sum (fun l _ => slice_nonneg _ (H_nn M) M r l)
    (show 0 ∈ range (r/2+1) by simp)

lemma coeff_nn (M r : ℕ) : 0 ≤ coeff (H M) M r :=
  (leading_nonneg w w_nonneg M r).trans (L_le_coeff M r)

lemma actual_slice (M r l : ℕ) (hM : 2048 ≤ M) (hr : r ≤ 100) (hl : 2*l ≤ r) :
    slice (H M) M r l ≤ S 2048 r l*leading w M r := by
  calc
    _ ≤ (M.multichoose l:ℚ)*leading w M (r-2*l) := by
      unfold slice leading psum
      rw [mul_sum]
      apply sum_le_sum
      intro s hs
      calc
        _ ≤ ((M.multichoose l:ℚ)*w s)*C (2*s) (r-2*l) :=
          mul_le_mul_of_nonneg_right (H_cap M s l (by simpa using hs)) (C_nonneg _ _)
        _ = _ := by unfold mass; ring
    _ ≤ _ := composition_slice w w_nonneg w_mono M r l hM hr hl

lemma rsum_eq (f : ℕ → ℚ) (n : ℕ) :
    Swarm.BBFM7.CompositionEdge.rsum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [Swarm.BBFM7.CompositionEdge.rsum]
  | succ n ih => rw [Swarm.BBFM7.CompositionEdge.rsum, sum_range_succ, ih]

lemma gap_eq (k l : ℕ) : Swarm.BBFM7.CompositionEdge.gap k l = gap k l := rfl

lemma a_eq (k : ℕ) : Swarm.BBFM7.CompositionEdge.a 2048 k = a k := by
  unfold Swarm.BBFM7.CompositionEdge.a a
  norm_num

/-- Mean deficit of one occupied slice, including all zero binomial tails. -/
theorem actual_slice_mean (M k l : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k)
    (hk' : k ≤ 99) (hl : 2*l+1 ≤ k) :
    (1-a k)*slice (H M) M (k-1) l ≤
      (∑ s ∈ range (M+1), H M s l*C (2*s) (degree k l)*u M k l s) +
        S 2048 (k-1) l*leading w M (k-1)*((k:ℚ)/(gap k l)^2) := by
  let r := degree k l
  let h := gap k l
  let D : ℕ → ℚ := fun s => ((M:ℚ)-s)/(M:ℚ)
  let K := (k:ℚ)/h
  let T : ℚ := M.multichoose l
  have hMq : 0 < (M:ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hMp : (2048:ℚ) ≤ M := by exact_mod_cast hM
  have hkq : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hh : 0 < h := gap_pos k l hl
  have hrh : h=(r:ℚ)+1 := gap_degree k l hl
  have hhk : h ≤ (k:ℚ) := by
    dsimp [h,gap]
    exact sub_le_self _ (by positivity)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht : K*((r:ℚ)/(2*(M:ℚ))) ≤ a k := by
    dsimp [K,a]
    have hkr : (k:ℚ)*(r:ℚ) ≤ ((k:ℚ)-1)*h := by
      rw [show (r:ℚ)=h-1 by linarith only [hrh]]
      nlinarith only [hhk]
    have h1 : (k:ℚ)*(r:ℚ)/h ≤ (k:ℚ)-1 :=
      (div_le_iff₀ hh).2 hkr
    have h2 : ((k:ℚ)-1)/(2*(M:ℚ)) ≤ ((k:ℚ)-1)/4096 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith only [mul_nonneg (show 0 ≤ (k:ℚ)-1 by
        have h : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        linarith)
        (show 0 ≤ 2*(M:ℚ)-4096 by linarith)]
    calc
      _ = ((k:ℚ)*(r:ℚ)/h)/(2*(M:ℚ)) := by ring
      _ ≤ ((k:ℚ)-1)/(2*(M:ℚ)) := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ _ := h2
  have hK1 : 1 ≤ K := (le_div_iff₀ hh).2 (by simpa using hhk)
  have hpoint (s : ℕ) : 1-a k ≤ u M k l s+K*D s := by
    have he : u M k l s+K*D s=K-K*((r:ℚ)/(2*(M:ℚ))) := by
      dsimp [u,K,D,h,r]
      field_simp [hMq.ne', (gap_pos k l hl).ne'] <;> ring
    rw [he]
    linarith only [hK1,ht]
  have hp : ∀ s ∈ range (M+1),
      (1-a k)*(H M s l*C (2*s) r) ≤
        H M s l*C (2*s) r*u M k l s +
        H M s l*C (2*s) r*(K*D s) := by
    intro s hs
    calc
      _ ≤ (H M s l*C (2*s) r)*(u M k l s+K*D s) :=
        mul_le_mul_of_nonneg_right (hpoint s) (mul_nonneg (H_nn M s l) (C_nonneg _ _))
      _ = _ := by ring
  have hsum := sum_le_sum hp
  rw [← mul_sum, sum_add_distrib] at hsum
  have hdef : (∑ s ∈ range (M+1), H M s l*C (2*s) r*(K*D s)) ≤
      T*leading w M r*((k:ℚ)/h^2) := by
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hm := first_bound w w_nonneg w_mono M r (by dsimp [r,degree]; omega)
    have hm' : mom1 (mass w r) M/(M:ℚ) ≤ leading w M r/h := by
      apply (div_le_div_iff₀ hMq hh).2
      rw [hrh]
      nlinarith only [hm]
    calc
      _ ≤ ∑ s ∈ range (M+1), T*mass w r s*(K*D s) := by
        apply sum_le_sum
        intro s hs
        have hsM : s ≤ M := by simpa using hs
        have hsMq : (s:ℚ) ≤ M := by exact_mod_cast hsM
        have hD : 0 ≤ D s := by dsimp [D]; exact div_nonneg (sub_nonneg.mpr hsMq) hMq.le
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK hD)
        unfold mass
        calc
          _ ≤ (T*w s)*C (2*s) r :=
            mul_le_mul_of_nonneg_right (H_cap M s l hsM) (C_nonneg _ _)
          _ = _ := by ring
      _ = (T*K)*(mom1 (mass w r) M/(M:ℚ)) := by
        unfold mom1
        rw [Finset.sum_div,mul_sum]
        apply sum_congr rfl
        intro s _
        dsimp [D]
        ring
      _ ≤ (T*K)*(leading w M r/h) :=
        mul_le_mul_of_nonneg_left hm' (mul_nonneg hT hK)
      _ = _ := by dsimp [K]; ring
  have hdom := composition_slice w w_nonneg w_mono M (k-1) l hM (by omega) (by omega)
  have hdef' : (∑ s ∈ range (M+1), H M s l*C (2*s) r*(K*D s)) ≤
      S 2048 (k-1) l*leading w M (k-1)*((k:ℚ)/h^2) :=
    hdef.trans (mul_le_mul_of_nonneg_right hdom (by positivity))
  have hsum' : (1-a k)*slice (H M) M (k-1) l ≤
      (∑ s ∈ range (M+1), H M s l*C (2*s) r*u M k l s) +
        (∑ s ∈ range (M+1), H M s l*C (2*s) r*(K*D s)) := hsum
  exact hsum'.trans (add_le_add_left hdef' _)

/-- Charge the first-moment deficit of every occupied slice, rather than
discarding all nonleading first moments. -/
theorem actual_joint_mean (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    A 2048 k*coeff (H M) M (k-1) ≤ joint (H M) M k 1 := by
  have hsum := sum_le_sum (fun l (hl : l ∈ range (count k)) =>
    actual_slice_mean M k l hM hk hk' (by
      have h := mem_range.mp hl
      unfold count at h
      omega))
  rw [← mul_sum, sum_add_distrib] at hsum
  have hleft : (∑ l ∈ range (count k), slice (H M) M (k-1) l) =
      coeff (H M) M (k-1) := rfl
  have hright : (∑ l ∈ range (count k), ∑ s ∈ range (M+1),
      H M s l*C (2*s) (degree k l)*u M k l s) = joint (H M) M k 1 := by
    simp [joint]
  rw [hleft, hright] at hsum
  have hpay : (∑ l ∈ range (count k),
      S 2048 (k-1) l*leading w M (k-1)*((k:ℚ)/(gap k l)^2)) ≤
      coeff (H M) M (k-1) * Swarm.BBFM7.CompositionEdge.rsum
        (fun l => S 2048 (k-1) l*((k:ℚ)/(gap k l)^2)) (count k) := by
    rw [rsum_eq, mul_sum]
    apply sum_le_sum
    intro l hl
    have hl' : 2*l ≤ k-1 := by
      have h := mem_range.mp hl
      unfold count at h
      omega
    have hS := weight_nonneg (k-1) l (by omega) hl'
    calc
      _ ≤ S 2048 (k-1) l*coeff (H M) M (k-1)*((k:ℚ)/(gap k l)^2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (L_le_coeff M (k-1)) hS) (by positivity)
      _ = _ := by ring
  have hpay' : (∑ l ∈ range (count k),
      S 2048 (k-1) l*leading w M (k-1)*((k:ℚ)/(gap k l)^2)) ≤
      coeff (H M) M (k-1) * Swarm.BBFM7.CompositionEdge.rsum
        (fun l => S 2048 (k-1) l*(k:ℚ)/(gap k l)^2) (count k) := by
    have he : (fun l => S 2048 (k-1) l*((k:ℚ)/(gap k l)^2)) =
        (fun l => S 2048 (k-1) l*(k:ℚ)/(gap k l)^2) := by
      funext l
      ring
    rw [← he]
    exact hpay
  unfold Swarm.BBFM7.CompositionEdge.meanLower
  rw [a_eq]
  simp only [gap_eq]
  change (1-a k-Swarm.BBFM7.CompositionEdge.rsum
    (fun l => S 2048 (k-1) l*(k:ℚ)/(gap k l)^2) (count k))*
      coeff (H M) M (k-1) ≤ _
  nlinarith only [hsum,hpay']

theorem actual_joint_error (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    centeredError (H M) M k ≤ coeff (H M) M (k-1)*centerBudget k := by
  unfold centeredError centerBudget
  rw [rsum_eq, mul_sum]
  apply sum_le_sum
  intro l hl
  have hl' : 2*l+1 ≤ k := by
    have h := mem_range.mp hl
    unfold count at h
    omega
  have hs := slice_centered_bound99 M k l hl' hM hk' w (fun s => H M s l)
    w_nonneg w_mono (M.multichoose l:ℚ) (by positivity)
    (fun s hs => H_cap M s l hs)
  have hd := composition_slice w w_nonneg w_mono M (k-1) l hM (by omega) (by omega)
  calc
    _ ≤ (M.multichoose l:ℚ)*leading w M (degree k l)*centerTerm k l := hs
    _ ≤ S 2048 (k-1) l*leading w M (k-1)*centerTerm k l :=
      mul_le_mul_of_nonneg_right hd (centerTerm_nonneg k l hl')
    _ ≤ S 2048 (k-1) l*coeff (H M) M (k-1)*centerTerm k l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L_le_coeff M (k-1))
        (weight_nonneg (k-1) l (by omega) (by omega))) (centerTerm_nonneg k l hl')
    _ = _ := by ring

theorem actual_boundary (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99) :
    slice (H M) M (k+1) (count k) ≤
      (2*(M:ℚ)/(k:ℚ))^2*coeff (H M) M (k-1)*B 2048 k := by
  let J := 2*(M:ℚ)/(k:ℚ)
  have hj : 0 ≤ J := by dsimp [J]; positivity
  have hkq : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have he : count k=(k+1)/2 := by unfold count; omega
  have hS := actual_slice M (k+1) (count k) hM (by omega) (by rw [he]; omega)
  have hu := Swarm.BBFM7.DirectSourceEdgeAssembly.leading_upper_step M (k-1) w w_nonneg
  rw [show k-1+1=k by omega, Nat.cast_sub (show 1 ≤ k by omega)] at hu
  have hu' : leading w M k ≤ J*leading w M (k-1) := by
    convert hu using 1 <;> dsimp [J] <;> ring
  have hv := Swarm.BBFM7.DirectSourceEdgeAssembly.leading_upper_step M k w w_nonneg
  have hc : 2*(M:ℚ)/((k:ℚ)+1) ≤ J := by
    dsimp [J]
    apply (div_le_div_iff₀ (by positivity) hkq).2
    nlinarith only [show 0 ≤ (M:ℚ) by positivity]
  have hnext : leading w M (k+1) ≤ J^2*coeff (H M) M (k-1) := by
    calc
      _ ≤ (2*(M:ℚ)/((k:ℚ)+1))*leading w M k := hv
      _ ≤ J*leading w M k := mul_le_mul_of_nonneg_right hc (leading_nonneg w w_nonneg M k)
      _ ≤ J*(J*leading w M (k-1)) := mul_le_mul_of_nonneg_left hu' hj
      _ = J^2*leading w M (k-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (L_le_coeff M (k-1)) (sq_nonneg _)
  calc
    _ ≤ S 2048 (k+1) (count k)*leading w M (k+1) := hS
    _ ≤ S 2048 (k+1) (count k)*(J^2*coeff (H M) M (k-1)) :=
      mul_le_mul_of_nonneg_left hnext (weight_nonneg _ _ (by omega) (by rw [he]; omega))
    _ = _ := by unfold Swarm.BBFM7.CompositionEdge.boundary; rw [he]; ring

end Swarm.BBFM7.CompositionJointTransport

#print axioms Swarm.BBFM7.CompositionJointTransport.fixed_centered
#print axioms Swarm.BBFM7.CompositionJointTransport.centered_ratio
#print axioms Swarm.BBFM7.CompositionJointTransport.actual_joint_mean
#print axioms Swarm.BBFM7.CompositionJointTransport.actual_joint_error
#print axioms Swarm.BBFM7.CompositionJointTransport.actual_boundary
