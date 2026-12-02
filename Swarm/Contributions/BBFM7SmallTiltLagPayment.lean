import Swarm.Contributions.BBFM7JointLagMoments

/-! Literal small-tilt lag payments for the direct binomial curvature route.
Unlike the near-one estimate, the unscaled geometric excess diverges as z
goes to zero. Scale by the actual Bernoulli probability at each level. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel
open JointMoments
namespace SmallTilt

noncomputable def prob (z : ℝ) : ℝ := z/(1+z)

lemma prob_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ prob z := by
  unfold prob
  positivity

lemma prob_pos (z : ℝ) (hz : 0 < z) : 0 < prob z := by
  unfold prob
  positivity

lemma prob_le_ninth (z : ℝ) (hz : 0 < z) (h : z ≤ 1/8) :
    prob z ≤ 1/9 := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+z by positivity)).2
  linarith

lemma rho_prob (z : ℝ) (hz : 0 < z) :
    1-rho z = 2*prob z*(1-prob z) := by
  unfold rho prob
  field_simp
  ring

lemma prob_square_ratio (z : ℝ) (hz : 0 < z) (h : z ≤ 1/8) :
    prob (z^2) ≤ prob z/6 ∧ prob (z^2) ≤ 1/64 := by
  have hsq : z^2 ≤ 1/64 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1/8+z by positivity)]
  constructor
  · unfold prob
    rw [div_div]
    apply (div_le_div_iff₀ (show 0 < 1+z^2 by positivity)
      (show 0 < (1+z)*6 by positivity)).2
    have hp := mul_nonneg hz.le (show 0 ≤ 1-6*z-5*z^2 by linarith)
    nlinarith only [hp]
  · unfold prob
    apply (div_le_iff₀ (show 0 < 1+z^2 by positivity)).2
    nlinarith only [hsq, sq_nonneg z]

/-- The relative second moment uses the test i(i-1), not a bound on
the absolute second moment. In particular it remains useful at the root. -/
theorem relative_second (w : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w (i+1) ≤ r*w i) :
    (1-r)*weighted w (fun i => (i:ℝ)^2) (n+1) ≤
      (1+r)*weighted w (fun i => (i:ℝ)) (n+1) := by
  have h := affine_test w (fun i => (i:ℝ)^2-(i:ℝ)) r n hr hw
    (by
      intro i
      cases i with
      | zero => norm_num
      | succ i =>
        have hp : 0 ≤ (i:ℝ) := by positivity
        push_cast
        nlinarith only [hp, sq_nonneg (i:ℝ)])
    (by norm_num) hs
  have he : (fun i : ℕ => ((i+1:ℕ):ℝ)^2-((i+1:ℕ):ℝ)) =
      (fun i : ℕ => (i:ℝ)^2+(i:ℝ)) := by
    funext i
    push_cast
    ring
  rw [he, weighted_sub, weighted_add] at h
  nlinarith only [h]

noncomputable def excessAvg (m a b : ℕ) (z : ℝ) (f : ℕ → ℝ) : ℝ :=
  weighted (excessWeight m a b z) f (a-b+1) /
    weighted (excessWeight m a b z) (fun _ => 1) (a-b+1)

lemma excessAvg_affine (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (A B C : ℝ) :
    excessAvg m a b z (fun i => A*f i+B*g i+C) =
      A*excessAvg m a b z f+B*excessAvg m a b z g+C := by
  unfold excessAvg
  simp only [weighted_add, weighted_scale]
  rw [weighted_const (excessWeight m a b z) (a-b+1) C]
  simp only [add_div, mul_div_assoc,
    div_self (ne_of_gt (normalizer_pos m a b ha z hz)), mul_one]

lemma excessAvg_nonneg (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ excessAvg m a b z f := by
  unfold excessAvg weighted
  exact div_nonneg (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (excessWeight_nonneg m a b z hz i) (hf i)))
    (by simpa only [weighted] using (normalizer_pos m a b ha z hz).le)

/-- All three finite geometric bounds for the actual source weights. -/
theorem normalized_excess (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 < z) :
    let E1 := excessAvg m a b z (fun i => (i:ℝ))
    let E2 := excessAvg m a b z (fun i => (i:ℝ)^2)
    (1-rho z)*E1 ≤ rho z ∧
    (1-rho z)^2*E2 ≤ rho z*(1+rho z) ∧
    (1-rho z)*E2 ≤ (1+rho z)*E1 := by
  dsimp
  have hW := normalizer_pos m a b ha z hz.le
  have h := actual_excess_moments m a b ha z hz
  dsimp at h
  have hr := relative_second (excessWeight m a b z) (rho z) (a-b)
    (rho_nonneg z) (excessWeight_nonneg m a b z hz.le)
    (excessWeight_step m a b ha z hz)
  unfold excessAvg
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hW).2 h.1
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hW).2 h.2
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hr hW.le

/-- Stronger than the separate constants in the original paper route:
p E[e] ≤ 1/2 and p² E[e²] ≤ 1/2, uniformly at every small tilt. -/
theorem scaled_excess (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 < z) (hsmall : z ≤ 1/8) :
    prob z * excessAvg m a b z (fun i => (i:ℝ)) ≤ 1/2 ∧
    (prob z)^2 * excessAvg m a b z (fun i => (i:ℝ)^2) ≤ 1/2 := by
  let p := prob z
  let r := rho z
  let E1 := excessAvg m a b z (fun i => (i:ℝ))
  let E2 := excessAvg m a b z (fun i => (i:ℝ)^2)
  change p*E1 ≤ 1/2 ∧ p^2*E2 ≤ 1/2
  have hp : 0 < p := prob_pos z hz
  have hp9 : p ≤ 1/9 := prob_le_ninth z hz hsmall
  have hq : 0 < 1-p := by linarith
  have hr : 1-r = 2*p*(1-p) := rho_prob z hz
  have hrq : r ≤ 1-p := by
    nlinarith only [hr, mul_nonneg hp.le (show 0 ≤ 1-2*p by linarith)]
  have hq2 : (1-p)^2 ≤ 1 := by
    nlinarith only [mul_nonneg hp.le (show 0 ≤ 2-p by linarith)]
  have hsmallprod : 0 ≤ 1-2*p*(1+(1-p)^2) := by
    have h := mul_nonneg hp.le (sub_nonneg.mpr hq2)
    nlinarith only [h, hp9]
  have hr2 : r*(1+r) ≤ 2*(1-p)^2 := by
    have h := mul_nonneg (show 0 ≤ 2*p by positivity) hsmallprod
    have hid : 2*(1-p)^2-r*(1+r) =
        2*p*(1-2*p*(1+(1-p)^2)) := by
      have he : r = 1-2*p*(1-p) := by linarith only [hr]
      rw [he]
      ring
    linarith only [hid, h]
  have hm := normalized_excess m a b ha z hz
  change (1-r)*E1 ≤ r ∧ (1-r)^2*E2 ≤ r*(1+r) ∧
    (1-r)*E2 ≤ (1+r)*E1 at hm
  constructor
  · have h : (1-p)*(2*(p*E1)) ≤ (1-p)*1 := by
      calc
        _ = (1-r)*E1 := by rw [hr]; ring
        _ ≤ r := hm.1
        _ ≤ _ := by simpa using hrq
    have h' := le_of_mul_le_mul_left h hq
    linarith only [h']
  · have h : (1-p)^2*(4*(p^2*E2)) ≤ (1-p)^2*2 := by
      calc
        _ = (1-r)^2*E2 := by rw [hr]; ring
        _ ≤ r*(1+r) := hm.2.1
        _ ≤ _ := by simpa only [mul_comm] using hr2
    have h' := le_of_mul_le_mul_left h (sq_pos_of_pos hq)
    linarith only [h']

/-- The conditional lag is m-a plus the geometric excess. Retain
the conditional first moment in the square expansion. -/
theorem conditional_scaled (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 < z) (hsmall : z ≤ 1/8) :
    let x := prob z*((m-a:ℕ):ℝ)
    conditional m a b z (fun l => prob z*(l:ℝ)) ≤ x+1/2 ∧
    conditional m a b z (fun l => (prob z*(l:ℝ))^2) ≤ x^2+x+1/2 := by
  dsimp
  let p := prob z
  let x := p*((m-a:ℕ):ℝ)
  let E1 := excessAvg m a b z (fun i => (i:ℝ))
  let E2 := excessAvg m a b z (fun i => (i:ℝ)^2)
  have hx : 0 ≤ x := by dsimp [x, p]; exact mul_nonneg (prob_nonneg z hz.le) (by positivity)
  have h := scaled_excess m a b ha z hz hsmall
  change p*E1 ≤ 1/2 ∧ p^2*E2 ≤ 1/2 at h
  have h1 : conditional m a b z (fun l => p*(l:ℝ)) = p*E1+x := by
    change excessAvg m a b z (fun i => p*((m-a+i:ℕ):ℝ)) = _
    have he : (fun i : ℕ => p*((m-a+i:ℕ):ℝ)) =
        (fun i : ℕ => p*(i:ℝ)+0*(i:ℝ)^2+x) := by
      funext i
      rw [Nat.cast_add]
      dsimp [x]
      ring
    rw [he, excessAvg_affine m a b ha z hz.le]
    simp [E1]
  have h2 : conditional m a b z (fun l => (p*(l:ℝ))^2) =
      p^2*E2+2*x*(p*E1)+x^2 := by
    change excessAvg m a b z (fun i => (p*((m-a+i:ℕ):ℝ))^2) = _
    have he : (fun i : ℕ => (p*((m-a+i:ℕ):ℝ))^2) =
        (fun i : ℕ => p^2*(i:ℝ)^2+(2*x*p)*(i:ℝ)+x^2) := by
      funext i
      rw [Nat.cast_add]
      dsimp [x]
      ring
    rw [he, excessAvg_affine m a b ha z hz.le]
    dsimp [E1, E2]
    ring
  change conditional m a b z (fun l => p*(l:ℝ)) ≤ x+1/2 ∧
    conditional m a b z (fun l => (p*(l:ℝ))^2) ≤ x^2+x+1/2
  rw [h1, h2]
  have hc := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 2*x by positivity)
  constructor <;> linarith only [h.1, h.2, hc]

/-- One dyadic child, with its actual cap and its own squared tilt. -/
theorem child_scaled (M l : ℕ) (hl : l ≤ M) (z : ℝ)
    (hz : 0 < z) (hsmall : z ≤ 1/8) :
    let y := prob z*(l:ℝ)
    conditional (M/2) ((M-l)/2) 0 (z^2) (fun j => prob (z^2)*(j:ℝ))
      ≤ y/12+1/128+1/2 ∧
    conditional (M/2) ((M-l)/2) 0 (z^2) (fun j => (prob (z^2)*(j:ℝ))^2)
      ≤ y^2/144+(1/12+1/768)*y+1/16384+1/128+1/2 := by
  dsimp
  have hz2 : 0 < z^2 := by positivity
  have hsmall2 : z^2 ≤ 1/8 := by
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hsmall)]
  have h := conditional_scaled (M/2) ((M-l)/2) 0 (by omega) (z^2) hz2 hsmall2
  let x := prob (z^2)*((M/2-(M-l)/2:ℕ):ℝ)
  let y := prob z*(l:ℝ)
  change conditional (M/2) ((M-l)/2) 0 (z^2) (fun j => prob (z^2)*(j:ℝ))
    ≤ x+1/2 ∧
    conditional (M/2) ((M-l)/2) 0 (z^2) (fun j => (prob (z^2)*(j:ℝ))^2)
    ≤ x^2+x+1/2 at h
  have hnat : 2*(M/2-(M-l)/2) ≤ l+1 := by omega
  have hc : 2*((M/2-(M-l)/2:ℕ):ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hnat
  have hcap : ((M/2-(M-l)/2:ℕ):ℝ) ≤ ((l:ℝ)+1)/2 := by linarith
  have hp := prob_square_ratio z hz hsmall
  have hx : 0 ≤ x := by dsimp [x]; exact mul_nonneg (prob_nonneg _ hz2.le) (by positivity)
  have hy : 0 ≤ y := by dsimp [y]; exact mul_nonneg (prob_nonneg _ hz.le) (by positivity)
  have hxy : x ≤ y/12+1/128 := by
    calc
      x ≤ prob (z^2)*(((l:ℝ)+1)/2) :=
        mul_le_mul_of_nonneg_left hcap (prob_nonneg _ hz2.le)
      _ = prob (z^2)*(l:ℝ)/2+prob (z^2)/2 := by ring
      _ ≤ y/12+1/128 := by
        have hh := mul_le_mul_of_nonneg_right hp.1 (show 0 ≤ (l:ℝ) by positivity)
        dsimp [y]
        linarith only [hh, hp.2]
  have hsq : x^2 ≤ (y/12+1/128)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ y/12+1/128+x by positivity)
    nlinarith only [hh]
  change _ ≤ y/12+1/128+1/2 ∧
    _ ≤ y^2/144+(1/12+1/768)*y+1/16384+1/128+1/2
  constructor
  · linarith only [h.1, hxy]
  · nlinarith only [h.2, hxy, hsq]

lemma tilt_succ (d : ℕ) (z : ℝ) : levelTilt (d+1) z = (levelTilt d z)^2 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => exact ih (z^2)

lemma tilt_range (d : ℕ) (z : ℝ) (hz : 0 < z) (hs : z ≤ 1/8) :
    0 < levelTilt d z ∧ levelTilt d z ≤ 1/8 := by
  induction d with
  | zero => exact ⟨hz, hs⟩
  | succ d ih =>
    rw [tilt_succ]
    constructor
    · exact sq_pos_of_pos ih.1
    · nlinarith [mul_nonneg ih.1.le (sub_nonneg.mpr ih.2)]

/-- Actual joint lag law: squared scaled lag has norm at most 3/4,
and the stronger first-moment invariant is retained. No independence. -/
theorem actual_small_tilt_joint (d m b : ℕ) (z : ℝ) (hz : 0 < z) (hs : z ≤ 1/8) :
    pathExpect d m m b z (fun l => prob (levelTilt d z)*(l:ℝ)) ≤ 9/16 ∧
    pathExpect d m m b z (fun l => (prob (levelTilt d z)*(l:ℝ))^2) ≤ 9/16 := by
  induction d with
  | zero =>
    have h := conditional_scaled m m b le_rfl z hz hs
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0)] at h
    change conditional m m b z (fun l => prob z*(l:ℝ)) ≤ _ ∧
      conditional m m b z (fun l => (prob z*(l:ℝ))^2) ≤ _
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  | succ d ih =>
    have ht := tilt_range d z hz hs
    simp only [tilt_succ]
    constructor
    · rw [path_append]
      have h := path_mono d m m b le_rfl z hz.le
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
          ((levelTilt d z)^2) (fun j => prob ((levelTilt d z)^2)*(j:ℝ)))
        (fun l => 0*(prob (levelTilt d z)*(l:ℝ))^2+
          (1/12)*(prob (levelTilt d z)*(l:ℝ))+(1/128+1/2)) (by
          intro l hl
          have hh := (child_scaled (levelRow d m) l hl (levelTilt d z) ht.1 ht.2).1
          linarith only [hh])
      rw [path_linear d m m b le_rfl z hz.le
        (fun l => (prob (levelTilt d z)*(l:ℝ))^2)
        (fun l => prob (levelTilt d z)*(l:ℝ)) 0 (1/12) (1/128+1/2)] at h
      linarith only [h, ih.1]
    · rw [path_append]
      have h := path_mono d m m b le_rfl z hz.le
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
          ((levelTilt d z)^2) (fun j => (prob ((levelTilt d z)^2)*(j:ℝ))^2))
        (fun l => (1/144)*(prob (levelTilt d z)*(l:ℝ))^2+
          (1/12+1/768)*(prob (levelTilt d z)*(l:ℝ))+(1/16384+1/128+1/2)) (by
          intro l hl
          have hh := (child_scaled (levelRow d m) l hl (levelTilt d z) ht.1 ht.2).2
          linarith only [hh])
      rw [path_linear d m m b le_rfl z hz.le
        (fun l => (prob (levelTilt d z)*(l:ℝ))^2)
        (fun l => prob (levelTilt d z)*(l:ℝ))
        (1/144) (1/12+1/768) (1/16384+1/128+1/2)] at h
      linarith only [h, ih.1, ih.2]

noncomputable def deficit (z : ℝ) : ℝ := 2*(prob z-prob (z^2))

lemma deficit_rho (z : ℝ) (hz : 0 < z) :
    deficit z*rho z = (1-rho z)*(1-2*prob z) := by
  unfold deficit rho prob
  field_simp
  ring

/-- The actual root payment is centered at one, not at a separately
estimated mean. Valid for both the source and positive-core root cap. -/
theorem actual_root_centered (m b : ℕ) (z : ℝ)
    (hz : 0 < z) (hs : z ≤ 1/8) :
    conditional m m b z (fun l => deficit z*(l:ℝ)) ≤ 1 ∧
    conditional m m b z (fun l => (deficit z*(l:ℝ)-1)^2) ≤ 1 := by
  let p := prob z
  let r := rho z
  let a := deficit z
  let E1 := excessAvg m m b z (fun i => (i:ℝ))
  let E2 := excessAvg m m b z (fun i => (i:ℝ)^2)
  have hp : 0 < p := prob_pos z hz
  have hratio := (prob_square_ratio z hz hs).1
  have ha : 0 ≤ a := by dsimp [a, deficit, p] at *; linarith only [hratio, hp]
  have hr : 0 < r := by dsimp [r, rho]; positivity
  have hr1 : 0 < 1-r := sub_pos.mpr (rho_lt_one z hz)
  have he : a*r = (1-r)*(1-2*p) := deficit_rho z hz
  have har : a*r ≤ 1-r := by
    nlinarith only [he, mul_nonneg hr1.le (show 0 ≤ 2*p by positivity)]
  have hpoly : 1-r = 2*p*(1-p) := rho_prob z hz
  have haux : (1-2*p)*(1+r) ≤ 2*r := by
    nlinarith only [hpoly, sq_nonneg p, mul_nonneg hp.le hr.le]
  have ha2 : a*(1+r) ≤ 2*(1-r) := by
    apply le_of_mul_le_mul_left _ hr
    calc
      r*(a*(1+r)) = (1-r)*((1-2*p)*(1+r)) := by
        calc
          _ = (a*r)*(1+r) := by ring
          _ = _ := by rw [he]; ring
      _ ≤ (1-r)*(2*r) := mul_le_mul_of_nonneg_left haux hr1.le
      _ = _ := by ring
  have hm := normalized_excess m m b le_rfl z hz
  change (1-r)*E1 ≤ r ∧ (1-r)^2*E2 ≤ r*(1+r) ∧
    (1-r)*E2 ≤ (1+r)*E1 at hm
  have hE1 : 0 ≤ E1 := excessAvg_nonneg m m b le_rfl z hz.le _ (fun _ => by positivity)
  have h1 : a*E1 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hr1
    calc
      (1-r)*(a*E1) = a*((1-r)*E1) := by ring
      _ ≤ a*r := mul_le_mul_of_nonneg_left hm.1 ha
      _ ≤ (1-r)*1 := by simpa only [mul_one] using har
  have h2 : a*E2 ≤ 2*E1 := by
    apply le_of_mul_le_mul_left _ hr1
    calc
      (1-r)*(a*E2) = a*((1-r)*E2) := by ring
      _ ≤ a*((1+r)*E1) := mul_le_mul_of_nonneg_left hm.2.2 ha
      _ = (a*(1+r))*E1 := by ring
      _ ≤ (2*(1-r))*E1 := mul_le_mul_of_nonneg_right ha2 hE1
      _ = _ := by ring
  have hcenter := mul_le_mul_of_nonneg_left h2 ha
  have hlin : conditional m m b z (fun l => a*(l:ℝ)) = a*E1 := by
    change excessAvg m m b z (fun i => a*((m-m+i:ℕ):ℝ)) = _
    simp only [Nat.sub_self, zero_add]
    have hid : (fun i : ℕ => a*(i:ℝ)) =
        (fun i : ℕ => a*(i:ℝ)+0*(i:ℝ)^2+0) := by
      funext i
      ring
    rw [hid, excessAvg_affine m m b le_rfl z hz.le]
    dsimp [E1]
    ring
  have hsq : conditional m m b z (fun l => (a*(l:ℝ)-1)^2) =
      a^2*E2-2*a*E1+1 := by
    change excessAvg m m b z (fun i => (a*((m-m+i:ℕ):ℝ)-1)^2) = _
    simp only [Nat.sub_self, zero_add]
    have hid : (fun i : ℕ => (a*(i:ℝ)-1)^2) =
        (fun i : ℕ => a^2*(i:ℝ)^2+(-2*a)*(i:ℝ)+1) := by
      funext i
      ring
    rw [hid, excessAvg_affine m m b le_rfl z hz.le]
    dsimp [E1, E2]
    ring
  change conditional m m b z (fun l => a*(l:ℝ)) ≤ 1 ∧
    conditional m m b z (fun l => (a*(l:ℝ)-1)^2) ≤ 1
  rw [hlin, hsq]
  exact ⟨h1, by nlinarith only [hcenter]⟩

#print axioms relative_second
#print axioms actual_small_tilt_joint
#print axioms actual_root_centered

end SmallTilt
end Swarm.BBFM7.SourcePathKernel
