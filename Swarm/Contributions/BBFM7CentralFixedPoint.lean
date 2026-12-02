import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Arithmetic soundness of the fixed-point coarse-prefix checker of PR #162.
The weight and alignment bounds below are local operation contracts.
The normalized probability and signed envelope bounds are proved with
exact real/Nat arithmetic, independently of the polynomial or path law.
The finite list of accepted envelopes is not yet replayed here.
-/

open scoped BigOperators
open Finset

namespace Swarm.BBFM7.CentralFixedPoint

noncomputable def delta : ℝ := 1 / (2 : ℝ)^61

private lemma delta_nonneg : 0 ≤ delta := by
  unfold delta
  positivity

def Loss (x a e : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ x ∧ x - a ≤ e * x

/-- Exact quotient and remainder: the natural division is a directed floor. -/
theorem floor_mul (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) ∧
    (n : ℝ) - ((n / d : ℕ) : ℝ) * (d : ℝ) < (d : ℝ) := by
  have he : ((n % d : ℕ) : ℝ) +
      (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mod_add_div n d
  have hlt : ((n % d : ℕ) : ℝ) < (d : ℝ) := by
    exact_mod_cast Nat.mod_lt n hd
  have hn : 0 ≤ ((n % d : ℕ) : ℝ) := by positivity
  constructor <;> nlinarith only [he, hlt, hn]

/-- Downward normalization with a retained leading 62-bit mantissa.
This is the right-shift branch; left shifts and zero are exact. -/
theorem truncate_sound (n d : ℕ) (hd : 0 < d)
    (hmin : 2^61 ≤ n / d) :
    Loss (n : ℝ) (((n / d : ℕ) : ℝ) * (d : ℝ)) delta := by
  have h := floor_mul n d hd
  have hm : (2 : ℝ)^61 ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast hmin
  have hp := mul_le_mul_of_nonneg_right hm (show 0 ≤ (d : ℝ) by positivity)
  have hn : (d : ℝ) * (2 : ℝ)^61 ≤ (n : ℝ) := by
    nlinarith only [hp, h.1]
  have hdiv : (d : ℝ) ≤ (n : ℝ)/(2 : ℝ)^61 :=
    (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^61)).2 hn
  have hpay : (d : ℝ) ≤ delta * (n : ℝ) := by
    simpa [delta, div_eq_mul_inv, mul_comm] using hdiv
  exact ⟨by positivity, h.1, (le_of_lt h.2).trans hpay⟩

theorem exact_loss (x : ℝ) (hx : 0 ≤ x) : Loss x x 0 := by
  exact ⟨hx, le_rfl, by simp⟩

theorem loss_scale {x a e u : ℝ} (h : Loss x a e) (hu : 0 ≤ u) :
    Loss (x*u) (a*u) e := by
  refine ⟨mul_nonneg h.1 hu, mul_le_mul_of_nonneg_right h.2.1 hu, ?_⟩
  have hh := mul_le_mul_of_nonneg_right h.2.2 hu
  nlinarith only [hh]

/-- Losses add under nonnegative multiplication; no stochastic assumption. -/
theorem loss_product {x y a b e f : ℝ}
    (ha : Loss x a e) (hb : Loss y b f) (hf : 0 ≤ f) :
    Loss (x*y) (a*b) (e+f) := by
  have hx : 0 ≤ x := ha.1.trans ha.2.1
  have hy : 0 ≤ y := hb.1.trans hb.2.1
  refine ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2.1 hb.2.1 hb.1 hx, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right ha.2.2 hy
  have h2 := mul_le_mul_of_nonneg_left hb.2.2 ha.1
  have h3 := mul_le_mul_of_nonneg_right ha.2.1 (mul_nonneg hf hy)
  nlinarith only [h1, h2, h3]

/-- Two successive downward rounding errors add. -/
theorem loss_compose {x a b e f : ℝ}
    (ha : Loss x a e) (hb : Loss a b f) (hf : 0 ≤ f) :
    Loss x b (e+f) := by
  refine ⟨hb.1, hb.2.1.trans ha.2.1, ?_⟩
  have hh := mul_le_mul_of_nonneg_left ha.2.1 hf
  nlinarith only [ha.2.2, hb.2.2, hh]

theorem loss_weaken {x a e f : ℝ} (h : Loss x a e) (hef : e ≤ f) :
    Loss x a f :=
  ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_right hef (h.1.trans h.2.1))⟩

/-- The actual sequential tilted powers lose at most j units of delta. -/
theorem power_rounding (y : ℝ) (p : ℕ → ℝ) (hy : 0 ≤ y)
    (hzero : p 0 = 1) (hstep : ∀ j, Loss (p j*y) (p (j+1)) delta) :
    ∀ j, Loss (y^j) (p j) ((j : ℝ)*delta) := by
  intro j
  induction j with
  | zero => simp [Loss, hzero]
  | succ j ih =>
    have h := loss_compose (loss_scale ih hy) (hstep j) delta_nonneg
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using h

/-- A coefficient truncation, j power truncations, and the final product
normalization account for exactly j+2 units of delta. -/
theorem tilted_weight_rounding (c a y p v : ℝ) (j : ℕ)
    (hc : Loss c a delta) (hp : Loss (y^j) p ((j : ℝ)*delta))
    (hv : Loss (a*p) v delta) :
    Loss (c*y^j) v (((j : ℝ)+2)*delta) := by
  have h := loss_compose
    (loss_product hc hp (mul_nonneg (by positivity) delta_nonneg)) hv delta_nonneg
  have he : delta+(j : ℝ)*delta+delta = ((j : ℝ)+2)*delta := by ring
  rw [he] at h
  exact h

/-- The relative loss of the aligned array, using one alignment unit per
coefficient. The chosen maximum mantissa pays for that unit. -/
theorem aligned_mass_loss (D : ℕ) (w v a : ℕ → ℝ) (u : ℝ)
    (hw : ∀ i ∈ Finset.range (D+1), Loss (w i) (v i) (((D : ℝ)+2)*delta))
    (ha : ∀ i ∈ Finset.range (D+1), 0 ≤ a i ∧ a i ≤ v i ∧ v i-a i ≤ u)
    (hmax : u ≤ delta * (∑ i ∈ Finset.range (D+1), w i)) :
    (∑ i ∈ Finset.range (D+1), w i) - (∑ i ∈ Finset.range (D+1), a i) ≤
      (2*(D : ℝ)+3)*delta*(∑ i ∈ Finset.range (D+1), w i) := by
  have hsum : (∑ i ∈ Finset.range (D+1), (w i - a i)) ≤
      ∑ i ∈ Finset.range (D+1), ((((D : ℝ)+2)*delta*w i)+u) := by
    apply Finset.sum_le_sum
    intro i hi
    have h1 := (hw i hi).2.2
    have h2 := (ha i hi).2.2
    linarith only [h1, h2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have he : (∑ _i ∈ Finset.range (D+1), u) = ((D : ℝ)+1)*u := by
    simp [nsmul_eq_mul]
  rw [he] at hsum
  have hmul := mul_le_mul_of_nonneg_left hmax (show 0 ≤ (D : ℝ)+1 by positivity)
  change (∑ i ∈ Finset.range (D+1), w i)-(∑ i ∈ Finset.range (D+1), a i) ≤ _
  -- Keep the multiplier comparison explicit; the final step is algebra.
  calc
    _ ≤ ((D : ℝ)+2)*delta*(∑ i ∈ Finset.range (D+1), w i)+((D : ℝ)+1)*u := hsum
    _ ≤ ((D : ℝ)+2)*delta*(∑ i ∈ Finset.range (D+1), w i)+
        ((D : ℝ)+1)*(delta*(∑ i ∈ Finset.range (D+1), w i)) := add_le_add_right hmul _
    _ = _ := by ring

/-- A sharper coordinate normalization inequality: total relative mass
loss, not twice that loss, bounds every normalized coordinate error. -/
theorem normalized_coordinate (w a S T : ℝ)
    (hS : 0 < S) (hT : 0 < T) (hTS : T ≤ S)
    (ha : 0 ≤ a) (haw : a ≤ w) (haT : a ≤ T)
    (hd : w-a ≤ S-T) :
    |a/T-w/S| ≤ (S-T)/S := by
  have hupper : a/T ≤ (w+(S-T))/S := by
    apply (div_le_div_iff₀ hT hS).2
    have h1 := mul_nonneg (sub_nonneg.mpr haw) (le_of_lt hT)
    have h2 := mul_nonneg (sub_nonneg.mpr haT) (sub_nonneg.mpr hTS)
    nlinarith only [h1,h2]
  have hlower : (w-(S-T))/S ≤ a/T := by
    apply (div_le_div_iff₀ hS hT).2
    have h1 := mul_nonneg (show 0 ≤ a-(w-(S-T)) by linarith) (le_of_lt hT)
    have h2 := mul_nonneg ha (sub_nonneg.mpr hTS)
    nlinarith only [h1,h2]
  rw [add_div] at hupper
  rw [sub_div] at hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exact integer probability floor used by the C++ checker. -/
theorem probability_floor (a t scale : ℕ) (ht : 0 < t) (hs : 0 < scale) :
    0 ≤ (a : ℝ)/(t : ℝ) -
      (((scale*a)/t : ℕ) : ℝ)/(scale : ℝ) ∧
    (a : ℝ)/(t : ℝ) -
      (((scale*a)/t : ℕ) : ℝ)/(scale : ℝ) ≤ 1/(scale : ℝ) := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hsR : 0 < (scale : ℝ) := by exact_mod_cast hs
  have h := floor_mul (scale*a) t ht
  push_cast at h
  let q : ℝ := (((scale*a)/t : ℕ) : ℝ)
  have he : (a : ℝ)/(t : ℝ)-q/(scale : ℝ) =
      ((scale : ℝ)*(a : ℝ)-q*(t : ℝ))/((t : ℝ)*(scale : ℝ)) := by
    field_simp [ne_of_gt htR, ne_of_gt hsR]
  change 0 ≤ (a : ℝ)/(t : ℝ)-q/(scale : ℝ) ∧
      (a : ℝ)/(t : ℝ)-q/(scale : ℝ) ≤ 1/(scale : ℝ)
  rw [he]
  constructor
  · exact div_nonneg (sub_nonneg.mpr h.1) (mul_nonneg htR.le hsR.le)
  · apply (div_le_iff₀ (mul_pos htR hsR)).2
    have heq : (1/(scale : ℝ))*((t : ℝ)*(scale : ℝ)) = (t : ℝ) := by
      field_simp [ne_of_gt hsR]
    rw [heq]
    exact le_of_lt h.2

/-- Combined scalar budget. Here A is an aligned coefficient times the
common alignment unit, T the aligned mass in the same units. The last
premise is the exact natural-division floor of A/T. -/
theorem fixedpoint_budget (D : ℕ) (w A S T q : ℝ)
    (hS : 0 < S) (hT : 0 < T) (hTS : T ≤ S)
    (hA : 0 ≤ A) (hAw : A ≤ w) (hAT : A ≤ T) (hd : w-A ≤ S-T)
    (hmass : S-T ≤ (2*(D : ℝ)+3)*delta*S)
    (hf : 0 ≤ A/T-q ∧ A/T-q ≤ 1/(2 : ℝ)^60) :
    |q-w/S| ≤ (4*(D : ℝ)+16)/(2 : ℝ)^60 := by
  have h := normalized_coordinate w A S T hS hT hTS hA hAw hAT hd
  have hrel : (S-T)/S ≤ (2*(D : ℝ)+3)*delta := (div_le_iff₀ hS).2 hmass
  have hq : |q-A/T| ≤ 1/(2 : ℝ)^60 := by
    apply abs_le.mpr
    constructor <;> linarith only [hf.1,hf.2]
  calc
    |q-w/S| = |(q-A/T)+(A/T-w/S)| := by rw [show q-w/S = (q-A/T)+(A/T-w/S) by ring]
    _ ≤ |q-A/T|+|A/T-w/S| := abs_add_le _ _
    _ ≤ 1/(2 : ℝ)^60+(2*(D : ℝ)+3)*delta := add_le_add hq (h.trans hrel)
    _ ≤ _ := by
      unfold delta
      have hD : 0 ≤ (D : ℝ) := by positivity
      norm_num
      linarith only [hD]

/-- The precise signed integer acceptance rule (viewed in the reals).
The central coefficient has error 2E and the neighbors E each. -/
theorem curvature_from_fixedpoint (D : ℕ) (l c r L C R B Q : ℝ)
    (hl : |L/(2 : ℝ)^60-l| ≤ (4*(D : ℝ)+16)/(2 : ℝ)^60)
    (hc : |C/(2 : ℝ)^60-c| ≤ (4*(D : ℝ)+16)/(2 : ℝ)^60)
    (hr : |R/(2 : ℝ)^60-r| ≤ (4*(D : ℝ)+16)/(2 : ℝ)^60)
    (hcheck : B*Q ≤ 2*C-L-R-4*(4*(D : ℝ)+16)) :
    (B/(2 : ℝ)^60)*Q ≤ 2*c-l-r := by
  have hl' := (abs_le.mp hl).1
  have hc' := (abs_le.mp hc).2
  have hr' := (abs_le.mp hr).1
  have hh := div_le_div_of_nonneg_right hcheck (show 0 ≤ (2 : ℝ)^60 by positivity)
  norm_num at hl' hc' hr' hh ⊢
  nlinarith only [hl', hc', hr', hh]

/-- The exponent-alignment operation is exact downward natural division.
The lost amount is strictly less than the common alignment unit. -/
theorem align_floor (a d : ℕ) (u : ℝ) (hd : 0 < d) (hu : 0 ≤ u) :
    (((a/d : ℕ) : ℝ) * (d : ℝ))*u ≤ (a : ℝ)*u ∧
    (a : ℝ)*u - (((a/d : ℕ) : ℝ)*(d : ℝ))*u ≤ (d : ℝ)*u := by
  have h := floor_mul a d hd
  have h1 := mul_le_mul_of_nonneg_right h.1 hu
  have h2 := mul_le_mul_of_nonneg_right (le_of_lt h.2) hu
  exact ⟨h1, by nlinarith only [h2]⟩

/-- End-to-end normalization of the actual integer array. A nonzero
maximum aligned mantissa supplies both positive total mass and the
relative alignment unit bound. No mass-error premise is assumed. -/
theorem fixedpoint_array_sound (D : ℕ) (w v : ℕ → ℝ) (a : ℕ → ℕ) (u : ℝ)
    (hu : 0 < u)
    (hw : ∀ j ∈ Finset.range (D+1), Loss (w j) (v j) (((D : ℝ)+2)*delta))
    (ha : ∀ j ∈ Finset.range (D+1),
      (a j : ℝ)*u ≤ v j ∧ v j-(a j : ℝ)*u ≤ u)
    (hmax : ∃ j ∈ Finset.range (D+1), 2^61 ≤ a j)
    (i : ℕ) (hi : i ∈ Finset.range (D+1)) :
    |((((2^60*a i)/(∑ j ∈ Finset.range (D+1), a j) : ℕ) : ℝ) /
        (2 : ℝ)^60) - w i/(∑ j ∈ Finset.range (D+1), w j)| ≤
      (4*(D : ℝ)+16)/(2 : ℝ)^60 := by
  let s := Finset.range (D+1)
  let A : ℕ → ℝ := fun j => (a j : ℝ)*u
  let S : ℝ := ∑ j ∈ s, w j
  let T : ℝ := ∑ j ∈ s, A j
  let Tn : ℕ := ∑ j ∈ s, a j
  have hAn : ∀ j ∈ s, 0 ≤ A j := by
    intro j _
    dsimp [A]
    positivity
  have hAw : ∀ j ∈ s, A j ≤ w j :=
    fun j hj => (ha j hj).1.trans (hw j hj).2.1
  have hTS : T ≤ S := Finset.sum_le_sum hAw
  obtain ⟨j, hj, hjmax⟩ := hmax
  have hjR : (2 : ℝ)^61 ≤ (a j : ℝ) := by exact_mod_cast hjmax
  have hjA : (2 : ℝ)^61*u ≤ A j := mul_le_mul_of_nonneg_right hjR hu.le
  have hjT : A j ≤ T := Finset.single_le_sum hAn hj
  have hunit : (2 : ℝ)^61*u ≤ T := hjA.trans hjT
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hunit
  have hS : 0 < S := hT.trans_le hTS
  have hmul : u*(2 : ℝ)^61 ≤ S := by
    rw [mul_comm]
    exact hunit.trans hTS
  have hU : u ≤ delta*S := by
    have h : u ≤ S/(2 : ℝ)^61 :=
      (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^61)).2 hmul
    simpa [delta, div_eq_mul_inv, mul_comm] using h
  have hmass : S-T ≤ (2*(D : ℝ)+3)*delta*S :=
    aligned_mass_loss D w v A u hw
      (fun k hk => ⟨hAn k hk, (ha k hk).1, (ha k hk).2⟩) hU
  have hiT : A i ≤ T := Finset.single_le_sum hAn hi
  have hd : w i-A i ≤ S-T := by
    have hh : w i-A i ≤ ∑ k ∈ s, (w k-A k) :=
      Finset.single_le_sum (fun k hk => sub_nonneg.mpr (hAw k hk)) hi
    rw [Finset.sum_sub_distrib] at hh
    exact hh
  have hTn : 0 < Tn := by
    have hh : a j ≤ Tn := Finset.single_le_sum (fun k _ => Nat.zero_le (a k)) hj
    exact lt_of_lt_of_le (by omega) hh
  have hTnR : 0 < (Tn : ℝ) := by exact_mod_cast hTn
  have hTeq : T = (Tn : ℝ)*u := by
    dsimp [T,Tn,A]
    push_cast
    rw [Finset.sum_mul]
  have hratio : A i/T = (a i : ℝ)/(Tn : ℝ) := by
    rw [hTeq]
    dsimp [A]
    field_simp [ne_of_gt hu, ne_of_gt hTnR]
  have hf0 := probability_floor (a i) Tn (2^60) hTn (by positivity)
  have hf : 0 ≤ A i/T - (((2^60*a i)/Tn : ℕ) : ℝ)/(2 : ℝ)^60 ∧
      A i/T - (((2^60*a i)/Tn : ℕ) : ℝ)/(2 : ℝ)^60 ≤ 1/(2 : ℝ)^60 := by
    rw [hratio]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hf0
  exact fixedpoint_budget D (w i) (A i) S T _
    hS hT hTS (hAn i hi) (hAw i hi) hiT hd hmass hf

end Swarm.BBFM7.CentralFixedPoint
