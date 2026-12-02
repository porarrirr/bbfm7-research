import Swarm.Contributions.BBFM7CompositionSliceTransport
import Swarm.Contributions.BBFM7DirectSourceEdge

/-! All-slice moment bounds for the actual source composition majorant.
No monotonicity of the higher coefficient slices is assumed. -/

open Finset
open Swarm.BBFM7.LiteralEdgeMoments
open Swarm.BBFM7.DirectSourceEdgeBudget
open Swarm.BBFM7.DirectSourceEdgeSlices
open Swarm.BBFM7.DirectSourceEdgeAssembly (BlockEnvelope)
open Swarm.BBFM7.CompositionEdge (weight)

namespace Swarm.BBFM7.CompositionEdgeMoments

set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Swarm.BBFM7.CompositionSliceTransport

lemma composition_rsum_eq (f : ℕ → ℚ) (n : ℕ) :
    CompositionEdge.rsum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [CompositionEdge.rsum]
  | succ n ih => rw [CompositionEdge.rsum, sum_range_succ, ih]

lemma leading_le_coeff (M r : ℕ) (w : ℕ → ℚ) (H : ℕ → ℕ → ℚ)
    (env : BlockEnvelope M w H) :
    leading w M r ≤ coeff H M r := by
  rw [← DirectSourceEdgeAssembly.slice_zero M r w H env]
  unfold coeff
  exact single_le_sum (fun l _ => slice_nonneg H env.nonneg M r l)
    (show 0 ∈ range (r/2+1) by simp)

lemma slice_comp_upper (M r l : ℕ) (w : ℕ → ℚ) (H : ℕ → ℕ → ℚ)
    (hmajor : ∀ s ≤ M, ∀ l, H s l ≤ multi M l*w s) :
    slice H M r l ≤ multi M l*leading w M (r-2*l) := by
  unfold slice leading psum
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  have hsm : s ≤ M := by have := mem_range.mp hs; omega
  calc
    _ ≤ (multi M l*w s)*C (2*s) (r-2*l) :=
      mul_le_mul_of_nonneg_right (hmajor s hsm l) (C_nonneg _ _)
    _ = _ := by unfold mass; ring

def deficit (H : ℕ → ℕ → ℚ) (M k l : ℕ) : ℚ :=
  ∑ s ∈ range (M+1), H s l*C (2*s) (degree k l)*
    ((k : ℚ)/gap k l)*(((M : ℚ)-s)/(M : ℚ))

lemma gap_shift_le (M k l : ℕ) (hM : 2048 ≤ M) (hl : 2*l+1 ≤ k) :
    (degree k l : ℚ)/(2*(M : ℚ)) ≤ a k := by
  have hMp : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hrk : degree k l+1 ≤ k := by unfold degree; omega
  have hrkq : (degree k l : ℚ)+1 ≤ (k : ℚ) := by exact_mod_cast hrk
  have hm2048 : (2048 : ℚ) ≤ M := by exact_mod_cast hM
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  unfold a
  apply (div_le_div_iff₀ (show 0 < 2*(M : ℚ) by positivity)
    (show 0 < (4096 : ℚ) by norm_num)).2
  nlinarith only [hrkq,mul_nonneg (show 0 ≤ (k : ℚ)-1 by linarith)
    (show 0 ≤ 2*(M : ℚ)-4096 by linarith)]

lemma occupied_deficit_point (M k l s : ℕ) (hM : 2048 ≤ M)
    (hk : k ≤ 99) (hl : 2*l+1 ≤ k) :
    1-a k ≤ u M k l s +
      ((k : ℚ)/gap k l)*(((M : ℚ)-s)/(M : ℚ)) := by
  have hm : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hg := gap_pos k l hl
  have hgk : gap k l ≤ (k : ℚ) := by
    unfold gap
    linarith only [show 0 ≤ (l : ℚ) by positivity]
  have hK : 1 ≤ (k : ℚ)/gap k l := by
    apply (le_div_iff₀ hg).2
    simpa using hgk
  have ht := gap_shift_le M k l hM hl
  have ha1 : a k ≤ 1 := by
    have h : (k : ℚ) ≤ 99 := by exact_mod_cast hk
    unfold a
    linarith
  have ht1 : (degree k l : ℚ)/(2*(M : ℚ)) ≤ 1 := ht.trans ha1
  calc
    _ ≤ 1-(degree k l : ℚ)/(2*(M : ℚ)) := by linarith only [ht]
    _ ≤ ((k : ℚ)/gap k l)*(1-(degree k l : ℚ)/(2*(M : ℚ))) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr ht1)]
    _ = _ := by unfold u; field_simp [hm.ne',hg.ne']; ring

lemma deficit_bound (M k l : ℕ) (hM : 2048 ≤ M) (hk : k ≤ 99)
    (hl : 2*l+1 ≤ k) (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmw : Monotone w)
    (H : ℕ → ℕ → ℚ) (hmajor : ∀ s ≤ M, ∀ l, H s l ≤ multi M l*w s) :
    deficit H M k l ≤ multi M l*leading w M (degree k l)*((k : ℚ)/(gap k l)^2) := by
  let r := degree k l
  let K := (k : ℚ)/gap k l
  have hm : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hg := gap_pos k l hl
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h1 : mom1 (mass w r) M/(M : ℚ) ≤ leading w M r/gap k l := by
    apply (div_le_div_iff₀ hm hg).2
    rw [gap_degree k l hl]
    have h := first_bound w hw hmw M r (by dsimp [r,degree]; omega)
    dsimp [r] at *
    nlinarith only [h]
  unfold deficit
  calc
    _ ≤ ∑ s ∈ range (M+1), (multi M l*mass w r s)*K*
        (((M : ℚ)-s)/(M : ℚ)) := by
      apply sum_le_sum
      intro s hs
      have hsM : s ≤ M := by have := mem_range.mp hs; omega
      have hsq : (s : ℚ) ≤ M := by exact_mod_cast hsM
      have hdom := mul_le_mul_of_nonneg_right (hmajor s hsM l) (C_nonneg (2*s) r)
      have hdom' : H s l*C (2*s) r ≤ multi M l*mass w r s := by
        unfold mass
        rw [← mul_assoc]
        exact hdom
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom' hK)
        (div_nonneg (sub_nonneg.mpr hsq) hm.le)
    _ = (multi M l*K)*(mom1 (mass w r) M/(M : ℚ)) := by
      unfold mom1
      rw [Finset.sum_div, mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ (multi M l*K)*(leading w M r/gap k l) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (multi_nonneg _ _) hK)
    _ = _ := by dsimp [K,r]; field_simp [hg.ne']

/-- All occupied slices contribute to the mean. The deficit is charged
against the fixed-row composition bound without assuming H is monotone. -/
theorem joint_mean_lower99 (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmw : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H)
    (hmajor : ∀ s ≤ M, ∀ l, H s l ≤ multi M l*w s) :
    CompositionEdge.meanLower 2048 k*coeff H M (k-1) ≤ joint H M k 1 := by
  let A := coeff H M (k-1)
  let D := ∑ l ∈ range (count k), weight 2048 (k-1) l*((k : ℚ)/(gap k l)^2)
  have hA := leading_le_coeff M (k-1) w H env
  have hpoint : (1-a k)*A ≤ joint H M k 1 + ∑ l ∈ range (count k), deficit H M k l := by
    dsimp [A]
    rw [← joint_zero H M k]
    unfold joint deficit
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro l hl
    have hl' : 2*l+1 ≤ k := by have := mem_range.mp hl; unfold count at *; omega
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro s _
    have hp := occupied_deficit_point M k l s hM hk' hl'
    have h := mul_le_mul_of_nonneg_right hp (mul_nonneg (env.nonneg s l)
      (C_nonneg (2*s) (degree k l)))
    simpa only [pow_zero,pow_one,mul_one] using (show
      (1-a k)*(H s l*C (2*s) (degree k l)) ≤
        H s l*C (2*s) (degree k l)*u M k l s+
        H s l*C (2*s) (degree k l)*((k : ℚ)/gap k l)*(((M : ℚ)-s)/(M : ℚ)) by
          nlinarith only [h])
  have hsum : ∑ l ∈ range (count k), deficit H M k l ≤ A*D := by
    dsimp [D]
    rw [mul_sum]
    apply sum_le_sum
    intro l hl
    have hl' : 2*l+1 ≤ k := by have := mem_range.mp hl; unfold count at *; omega
    have hg := gap_pos k l hl'
    have hq : 0 ≤ (k : ℚ)/(gap k l)^2 := by positivity
    have hwgt := weight_nonneg (k-1) l (by omega) (by omega)
    have hd := deficit_bound M k l hM hk' hl' w hw hmw H hmajor
    have hcomp := composition_drop w hw hmw M (k-1) l hM (by omega) (by omega)
    calc
      _ ≤ multi M l*leading w M (degree k l)*((k : ℚ)/(gap k l)^2) := hd
      _ ≤ weight 2048 (k-1) l*leading w M (k-1)*((k : ℚ)/(gap k l)^2) :=
        mul_le_mul_of_nonneg_right hcomp hq
      _ ≤ weight 2048 (k-1) l*A*((k : ℚ)/(gap k l)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hwgt) hq
      _ = _ := by ring
  have haeq : CompositionEdge.a 2048 k = a k := by
    unfold CompositionEdge.a a
    norm_num
  have hgeq : CompositionEdge.gap k = gap k := by rfl
  have hmean : CompositionEdge.meanLower 2048 k = 1-a k-D := by
    unfold CompositionEdge.meanLower
    rw [composition_rsum_eq, haeq, hgeq]
    dsimp [D,count]
    congr 1
    apply sum_congr rfl
    intro l _
    ring
  rw [hmean]
  change (1-a k-D)*A ≤ joint H M k 1
  nlinarith only [hpoint,hsum]

theorem slice_error_bound99 (M k l : ℕ) (hk : 1 ≤ k)
    (hl : 2*l+1 ≤ k) (hM : 2048 ≤ M) (hk' : k ≤ 99)
    (w H : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hwmono : Monotone w)
    (T : ℚ) (hT : 0 ≤ T) (hH : ∀ s ≤ M, H s ≤ T*w s) :
    (∑ s ∈ range (M+1),
      H s*C (2*s) (degree k l)*(u M k l s-1)^2) ≤
      T*leading w M (degree k l)*(term k l) := by
  let r := degree k l
  let h := gap k l
  let a : ℚ := DirectSourceEdgeBudget.a k
  let L := leading w M r
  let D : ℕ → ℚ := fun s => ((M : ℚ)-s)/(M : ℚ)
  let K : ℚ := (k : ℚ)/h
  let z : ℚ := 2*(l : ℚ)/(k : ℚ)
  let t : ℚ := (r : ℚ)/(2*(M : ℚ))
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hMq : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hh := gap_pos k l hl
  have hhr : h=(r : ℚ)+1 := gap_degree k l hl
  have hrk : r+1 ≤ k := by dsimp [r,degree]; omega
  have hrkq : (r : ℚ)+1 ≤ (k : ℚ) := by exact_mod_cast hrk
  have hm2048 : (2048 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have ht : t ≤ a := by
    dsimp [t,a,DirectSourceEdgeBudget.a]
    apply (div_le_div_iff₀ (show 0 < 2*(M : ℚ) by positivity)
      (show 0 < (4096 : ℚ) by norm_num)).2
    nlinarith only [hrkq,mul_nonneg (show 0 ≤ (k : ℚ)-1 by linarith)
      (show 0 ≤ 2*(M : ℚ)-4096 by linarith)]
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ha0 : 0 ≤ a := a_nonneg k hk
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hL : 0 ≤ L := leading_nonneg w hw M r
  have hrM : r ≤ 2*M := by omega
  have h1 : mom1 (mass w r) M/(M : ℚ) ≤ L/h := by
    apply (div_le_div_iff₀ hMq hh).2
    change mom1 (mass w r) M*h ≤ L*(M : ℚ)
    rw [hhr]
    have hx := first_bound w hw hwmono M r hrM
    dsimp [L]
    nlinarith only [hx]
  have h2 : mom2 (mass w r) M/(M : ℚ)^2 ≤ 2*L/(h*(h+1)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    change mom2 (mass w r) M*(h*(h+1)) ≤ 2*L*(M : ℚ)^2
    rw [hhr]
    have hx := second_bound w hw hwmono M r hrM
    dsimp [L]
    nlinarith only [hx]
  have hpoint : ∀ s ∈ range (M+1),
      (u M k l s-1)^2 ≤ K^2*(z^2+D s^2+2*a*D s+a^2) := by
    intro s hs
    have hsM : s ≤ M := by have := mem_range.mp hs; omega
    have hsMq : (s : ℚ) ≤ (M : ℚ) := by exact_mod_cast hsM
    have hD : 0 ≤ D s := by
      dsimp [D]
      exact div_nonneg (sub_nonneg.mpr hsMq) hMq.le
    have he : u M k l s-1=K*(z-(D s+t)) := by
      dsimp [u,K,z,D,t,h,r]
      have hp := gap_pos k l hl
      unfold gap
      unfold gap at hp
      field_simp [hMq.ne',hkq.ne',hp.ne']
      ring
    have hsquare : (z-(D s+t))^2 ≤ z^2+(D s+t)^2 := by
      nlinarith only [mul_nonneg hz (add_nonneg hD ht0)]
    have hshift : (D s+t)^2 ≤ (D s+a)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
        (show 0 ≤ 2*D s+t+a by linarith)]
    rw [he,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    nlinarith only [hsquare,hshift]
  have hsum :
      (∑ s ∈ range (M+1), mass w r s*(z^2+D s^2+2*a*D s+a^2)) =
        (z^2+a^2)*L+mom2 (mass w r) M/(M : ℚ)^2+
          2*a*(mom1 (mass w r) M/(M : ℚ)) := by
    dsimp [L,leading,psum,mom1,mom2,D]
    rw [mul_sum, Finset.sum_div, Finset.sum_div, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    field_simp [hMq.ne']
    ring
  have hsum' : (∑ s ∈ range (M+1), mass w r s*(z^2+D s^2+2*a*D s+a^2)) ≤
      L*(z^2+2/(h*(h+1))+2*a/h+a^2) := by
    rw [hsum]
    have hp := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*a by positivity)
    calc
      _ ≤ (z^2+a^2)*L+2*L/(h*(h+1))+2*a*(L/h) := by linarith only [h2,hp]
      _ = _ := by ring
  have hscalar : K^2*(z^2+2/(h*(h+1))+2*a/h+a^2) = term k l := by
    dsimp [K,z,a,h,term]
    ring
  calc
    _ ≤ ∑ s ∈ range (M+1), (T*mass w r s)*
        (K^2*(z^2+D s^2+2*a*D s+a^2)) := by
      apply sum_le_sum
      intro s hs
      have hsm : s ≤ M := by have := mem_range.mp hs; omega
      have hc := C_nonneg (2*s) r
      have hwm : 0 ≤ T*mass w r s := mul_nonneg hT (mass_nonneg w hw r s)
      have hdom : H s*C (2*s) r ≤ T*mass w r s := by
        unfold mass
        calc
          _ ≤ (T*w s)*C (2*s) r := mul_le_mul_of_nonneg_right (hH s hsm) hc
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right hdom (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hpoint s hs) hwm)
    _ = (T*K^2)*(∑ s ∈ range (M+1),
        mass w r s*(z^2+D s^2+2*a*D s+a^2)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ (T*K^2)*(L*(z^2+2/(h*(h+1))+2*a/h+a^2)) :=
      mul_le_mul_of_nonneg_left hsum' (mul_nonneg hT (sq_nonneg K))
    _ = T*L*(term k l) := by rw [← hscalar]; ring


lemma varianceTerm_eq (k l : ℕ) (hl : 2*l+1 ≤ k) :
    CompositionEdge.varianceTerm 2048 k l = weight 2048 (k-1) l*term k l := by
  have hg := gap_pos k l hl
  have hk : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hgap : (k : ℚ)-2*(l : ℚ) ≠ 0 := by simpa [gap] using hg.ne'
  have hp : 1-2*(l : ℚ)/(k : ℚ) ≠ 0 := by
    apply ne_of_gt
    apply (sub_pos.mpr)
    apply (div_lt_one hk).2
    unfold gap at hg
    linarith
  unfold CompositionEdge.varianceTerm CompositionEdge.gap CompositionEdge.a term gap a
  field_simp [hk.ne',hgap,hp]
  ring

theorem joint_error99 (M k : ℕ) (hM : 2048 ≤ M) (hk : 4 ≤ k) (hk' : k ≤ 99)
    (w : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hmw : Monotone w)
    (H : ℕ → ℕ → ℚ) (env : BlockEnvelope M w H)
    (hmajor : ∀ s ≤ M, ∀ l, H s l ≤ multi M l*w s) :
    error H M k ≤ coeff H M (k-1)*CompositionEdge.varianceBudget 2048 k := by
  have hA := leading_le_coeff M (k-1) w H env
  unfold error CompositionEdge.varianceBudget
  rw [composition_rsum_eq, mul_sum]
  apply sum_le_sum
  intro l hl
  have hl' : 2*l+1 ≤ k := by have := mem_range.mp hl; unfold count at *; omega
  have hterm := DirectSourceEdgeAssembly.term_nonneg k l hl'
  have hwgt := weight_nonneg (k-1) l (by omega) (by omega)
  have hs := slice_error_bound99 M k l (by omega) hl' hM hk' w (fun s => H s l)
    hw hmw (multi M l) (multi_nonneg _ _) (fun s hs => hmajor s hs l)
  have hd := composition_drop w hw hmw M (k-1) l hM (by omega) (by omega)
  calc
    _ ≤ multi M l*leading w M (degree k l)*term k l := hs
    _ ≤ weight 2048 (k-1) l*leading w M (k-1)*term k l :=
      mul_le_mul_of_nonneg_right hd hterm
    _ ≤ weight 2048 (k-1) l*coeff H M (k-1)*term k l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hwgt) hterm
    _ = _ := by rw [varianceTerm_eq k l hl']; ring

end Swarm.BBFM7.CompositionEdgeMoments

#print axioms Swarm.BBFM7.CompositionEdgeMoments.joint_mean_lower99
#print axioms Swarm.BBFM7.CompositionEdgeMoments.joint_error99
