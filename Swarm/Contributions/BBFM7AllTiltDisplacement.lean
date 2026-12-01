import Swarm.Contributions.BBFM7SmallTiltLagPayment

/-! All-tilt scaled moments for the actual source's conditional dyadic law.
The all-depth bounds below remove the small-tilt restriction from the
moment inputs of the aggregate retained-variance saddle argument. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel
open JointMoments SmallTilt
namespace AllTiltDisplacement

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false

lemma prob_half (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) : prob z ≤ 1/2 := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+z by positivity)).2
  linarith

lemma prob_child_le (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    prob (z^2) ≤ prob z := by
  unfold prob
  apply (div_le_div_iff₀ (show 0 < 1+z^2 by positivity)
    (show 0 < 1+z by positivity)).2
  nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hhi)]

lemma prob_child_ratio (z : ℝ) (hz : 0 < z) :
    prob (z^2) ≤ (5/4)*z*prob z := by
  unfold prob
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (show 0 < 1+z^2 by positivity)
    (show 0 < 1+z by positivity)).2
  have h : 0 ≤ 5*z^2-4*z+1 := by nlinarith [sq_nonneg (2*z-1), sq_nonneg z]
  nlinarith only [mul_nonneg (sq_nonneg z) h]

lemma prob_child_square (z : ℝ) : prob (z^2) ≤ z^2 := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+z^2 by positivity)).2
  nlinarith only [sq_nonneg (z^2)]

/-- Exact geometric moment payment for every 0 < z ≤ 1. -/
theorem scaled_excess_all (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    prob z * excessAvg m a b z (fun i => (i:ℝ)) ≤ 1/2 ∧
    (prob z)^2 * excessAvg m a b z (fun i => (i:ℝ)^2) ≤ 3/4 := by
  let p := prob z
  let r := rho z
  let E1 := excessAvg m a b z (fun i => (i:ℝ))
  let E2 := excessAvg m a b z (fun i => (i:ℝ)^2)
  change p*E1 ≤ 1/2 ∧ p^2*E2 ≤ 3/4
  have hp : 0 < p := prob_pos z hz
  have hp2 : p ≤ 1/2 := prob_half z hz hhi
  have hq : 0 < 1-p := by linarith
  have hr : 1-r = 2*p*(1-p) := rho_prob z hz
  have hrq : r ≤ 1-p := by
    nlinarith only [hr, mul_nonneg hp.le (show 0 ≤ 1-2*p by linarith)]
  have hpoly : 0 ≤ 1+2*p-3*p^2+2*p^3 := by
    have h1 := mul_nonneg hp.le (show 0 ≤ 2-3*p by linarith)
    have h2 := mul_nonneg (show 0 ≤ 2*p by positivity) (sq_nonneg p)
    nlinarith only [h1,h2]
  have hr2 : r*(1+r) ≤ 3*(1-p)^2 := by
    have hid : 3*(1-p)^2-r*(1+r) = (1-2*p)*(1+2*p-3*p^2+2*p^3) := by
      have he : r = 1-2*p*(1-p) := by linarith only [hr]
      rw [he]
      ring
    linarith only [hid, mul_nonneg (show 0 ≤ 1-2*p by linarith) hpoly]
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
  · have h : (1-p)^2*(4*(p^2*E2)) ≤ (1-p)^2*3 := by
      calc
        _ = (1-r)^2*E2 := by rw [hr]; ring
        _ ≤ r*(1+r) := hm.2.1
        _ ≤ _ := by simpa only [mul_comm] using hr2
    have h' := le_of_mul_le_mul_left h (sq_pos_of_pos hq)
    linarith only [h']

/-- The actual conditional lag is the excess plus the deterministic cap loss. -/
theorem conditional_scaled_all (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    let x := prob z*((m-a:ℕ):ℝ)
    conditional m a b z (fun l => prob z*(l:ℝ)) ≤ x+1/2 ∧
    conditional m a b z (fun l => (prob z*(l:ℝ))^2) ≤ x^2+x+3/4 := by
  dsimp
  let p := prob z
  let x := p*((m-a:ℕ):ℝ)
  let E1 := excessAvg m a b z (fun i => (i:ℝ))
  let E2 := excessAvg m a b z (fun i => (i:ℝ)^2)
  have hx : 0 ≤ x := by dsimp [x,p]; exact mul_nonneg (prob_nonneg z hz.le) (by positivity)
  have h := scaled_excess_all m a b ha z hz hhi
  change p*E1 ≤ 1/2 ∧ p^2*E2 ≤ 3/4 at h
  have h1 : conditional m a b z (fun l => p*(l:ℝ)) = p*E1+x := by
    change excessAvg m a b z (fun i => p*((m-a+i:ℕ):ℝ)) = _
    have he : (fun i : ℕ => p*((m-a+i:ℕ):ℝ)) =
        (fun i : ℕ => p*(i:ℝ)+0*(i:ℝ)^2+x) := by
      funext i
      rw [Nat.cast_add]
      dsimp [x]
      ring
    rw [he,excessAvg_affine m a b ha z hz.le]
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
    rw [he,excessAvg_affine m a b ha z hz.le]
    dsimp [E1,E2]
    ring
  change conditional m a b z (fun l => p*(l:ℝ)) ≤ x+1/2 ∧
    conditional m a b z (fun l => (p*(l:ℝ))^2) ≤ x^2+x+3/4
  rw [h1,h2]
  have hc := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 2*x by positivity)
  constructor <;> linarith only [h.1,h.2,hc]

/-- Child cap payment with an arbitrary proved deterministic contraction.
This permits the improved exponentially small contraction at large strides. -/
theorem child_payment (M l : ℕ) (hl : l ≤ M) (z A B : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1)
    (hr : prob (z^2) ≤ 2*A*prob z) (hb : prob (z^2) ≤ 2*B) :
    let y := prob z*(l:ℝ)
    conditional (M/2) ((M-l)/2) 0 (z^2) (fun j => prob (z^2)*(j:ℝ))
      ≤ A*y+B+1/2 ∧
    conditional (M/2) ((M-l)/2) 0 (z^2) (fun j => (prob (z^2)*(j:ℝ))^2)
      ≤ A^2*y^2+(2*A*B+A)*y+B^2+B+3/4 := by
  dsimp
  have hz2 : 0 < z^2 := by positivity
  have hhi2 : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hhi),hhi]
  have h := conditional_scaled_all (M/2) ((M-l)/2) 0 (by omega) (z^2) hz2 hhi2
  let x := prob (z^2)*((M/2-(M-l)/2:ℕ):ℝ)
  let y := prob z*(l:ℝ)
  change conditional (M/2) ((M-l)/2) 0 (z^2) (fun j => prob (z^2)*(j:ℝ))
    ≤ x+1/2 ∧
    conditional (M/2) ((M-l)/2) 0 (z^2) (fun j => (prob (z^2)*(j:ℝ))^2)
      ≤ x^2+x+3/4 at h
  have hnat : 2*(M/2-(M-l)/2) ≤ l+1 := by omega
  have hc : 2*((M/2-(M-l)/2:ℕ):ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hnat
  have hcap : ((M/2-(M-l)/2:ℕ):ℝ) ≤ ((l:ℝ)+1)/2 := by linarith
  have hx : 0 ≤ x := by dsimp [x]; exact mul_nonneg (prob_nonneg _ hz2.le) (by positivity)
  have hxy : x ≤ A*y+B := by
    calc
      x ≤ prob (z^2)*(((l:ℝ)+1)/2) :=
        mul_le_mul_of_nonneg_left hcap (prob_nonneg _ hz2.le)
      _ = prob (z^2)*(l:ℝ)/2+prob (z^2)/2 := by ring
      _ ≤ A*y+B := by
        have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ (l:ℝ) by positivity)
        dsimp [y]
        nlinarith only [hh,hb]
  have hsq : x^2 ≤ (A*y+B)^2 := by
    exact pow_le_pow_left₀ hx hxy 2
  change _ ≤ A*y+B+1/2 ∧ _ ≤ A^2*y^2+(2*A*B+A)*y+B^2+B+3/4
  constructor
  · linarith only [h.1,hxy]
  · nlinarith only [h.2,hxy,hsq]

lemma tilt_all (d : ℕ) (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    0 < levelTilt d z ∧ levelTilt d z ≤ 1 := by
  induction d with
  | zero => exact ⟨hz,hhi⟩
  | succ d ih =>
    rw [tilt_succ]
    exact ⟨sq_pos_of_pos ih.1, by
      nlinarith only [mul_nonneg ih.1.le (sub_nonneg.mpr ih.2),ih.2]⟩

/-- Actual marginal first and second moments at a child, not a free
geometric random variable. All dependence on earlier levels is retained. -/
theorem actual_child_payment (d m b : ℕ) (z A B : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1)
    (hr : prob ((levelTilt d z)^2) ≤ 2*A*prob (levelTilt d z))
    (hb : prob ((levelTilt d z)^2) ≤ 2*B) :
    pathExpect (d+1) m m b z (fun l => prob (levelTilt (d+1) z)*(l:ℝ)) ≤
      A*pathExpect d m m b z (fun l => prob (levelTilt d z)*(l:ℝ))+B+1/2 ∧
    pathExpect (d+1) m m b z (fun l => (prob (levelTilt (d+1) z)*(l:ℝ))^2) ≤
      A^2*pathExpect d m m b z (fun l => (prob (levelTilt d z)*(l:ℝ))^2)+
      (2*A*B+A)*pathExpect d m m b z (fun l => prob (levelTilt d z)*(l:ℝ))+
      B^2+B+3/4 := by
  have ht := tilt_all d z hz hhi
  simp only [tilt_succ]
  constructor
  · rw [path_append]
    have h := path_mono d m m b le_rfl z hz.le
      (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
        ((levelTilt d z)^2) (fun j => prob ((levelTilt d z)^2)*(j:ℝ)))
      (fun l => 0*(prob (levelTilt d z)*(l:ℝ))^2+
        A*(prob (levelTilt d z)*(l:ℝ))+(B+1/2)) (by
        intro l hl
        have hh := (child_payment (levelRow d m) l hl _ A B ht.1 ht.2 hr hb).1
        linarith only [hh])
    rw [path_linear d m m b le_rfl z hz.le
      (fun l => (prob (levelTilt d z)*(l:ℝ))^2)
      (fun l => prob (levelTilt d z)*(l:ℝ)) 0 A (B+1/2)] at h
    linarith only [h]
  · rw [path_append]
    have h := path_mono d m m b le_rfl z hz.le
      (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
        ((levelTilt d z)^2) (fun j => (prob ((levelTilt d z)^2)*(j:ℝ))^2))
      (fun l => A^2*(prob (levelTilt d z)*(l:ℝ))^2+
        (2*A*B+A)*(prob (levelTilt d z)*(l:ℝ))+(B^2+B+3/4)) (by
        intro l hl
        have hh := (child_payment (levelRow d m) l hl _ A B ht.1 ht.2 hr hb).2
        linarith only [hh])
    rw [path_linear d m m b le_rfl z hz.le
      (fun l => (prob (levelTilt d z)*(l:ℝ))^2)
      (fun l => prob (levelTilt d z)*(l:ℝ)) (A^2) (2*A*B+A) (B^2+B+3/4)] at h
    linarith only [h]

/-- Uniform bounds for the source and both root-deleted families.
The square budget 3 improves the 81/16 budget in #143. -/
theorem actual_scaled_lag_moments (d m b : ℕ) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    pathExpect d m m b z (fun l => prob (levelTilt d z)*(l:ℝ)) ≤ 3/2 ∧
    pathExpect d m m b z (fun l => (prob (levelTilt d z)*(l:ℝ))^2) ≤ 3 := by
  induction d with
  | zero =>
    have h := conditional_scaled_all m m b le_rfl z hz hhi
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0)] at h
    change conditional m m b z (fun l => prob z*(l:ℝ)) ≤ _ ∧
      conditional m m b z (fun l => (prob z*(l:ℝ))^2) ≤ _
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  | succ d ih =>
    have ht := tilt_all d z hz hhi
    have ht2 := tilt_all (d+1) z hz hhi
    rw [tilt_succ] at ht2
    have h := actual_child_payment d m b z (1/2) (1/4) hz hhi
      (by simpa using prob_child_le (levelTilt d z) ht.1 ht.2)
      (by
        have hp := prob_half ((levelTilt d z)^2) ht2.1 ht2.2
        norm_num at hp ⊢
        exact hp)
    constructor
    · linarith only [h.1,ih.1]
    · linarith only [h.2,ih.1,ih.2]

/-- Sharper large-stride norm, including the actual source's adaptive
conditional cap. No probabilistic independence is introduced. -/
theorem actual_large_stride_square (d m b : ℕ) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    pathExpect (d+1) m m b z (fun l => (prob (levelTilt (d+1) z)*(l:ℝ))^2) ≤
      (7/8+(45/32)*levelTilt d z+(levelTilt d z)^2/2)^2 := by
  let t := levelTilt d z
  let A : ℝ := (5/8)*t
  let B : ℝ := t^2/2
  have ht : 0 < t := (tilt_all d z hz hhi).1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : prob (t^2) ≤ 2*A*prob t := by
    have h := prob_child_ratio t ht
    dsimp [A]
    nlinarith only [h]
  have hb : prob (t^2) ≤ 2*B := by
    dsimp [B]
    linarith only [prob_child_square t]
  have h := (actual_child_payment d m b z A B hz hhi hr hb).2
  have hm := actual_scaled_lag_moments d m b z hz hhi
  have h1 := mul_le_mul_of_nonneg_left hm.1 (show 0 ≤ 2*A*B+A by positivity)
  have h2 := mul_le_mul_of_nonneg_left hm.2 (sq_nonneg A)
  have hsum : pathExpect (d+1) m m b z
      (fun l => (prob (levelTilt (d+1) z)*(l:ℝ))^2) ≤
      A^2*3+(2*A*B+A)*(3/2)+B^2+B+3/4 := by
    linarith only [h,h1,h2]
  have hbudget : A^2*3+(2*A*B+A)*(3/2)+B^2+B+3/4 ≤ (7/8+(9/4)*A+B)^2 := by
    nlinarith only [sq_nonneg A, hA,hB,mul_nonneg hA hB]
  calc
    _ ≤ (7/8+(9/4)*A+B)^2 := hsum.trans hbudget
    _ = _ := by dsimp [A,B,t]; ring

lemma tilt_exp (d : ℕ) (lambda : ℝ) :
    levelTilt d (Real.exp (-lambda)) = Real.exp (-lambda*(2:ℝ)^d) := by
  induction d with
  | zero => simp [levelTilt]
  | succ d ih =>
    rw [tilt_succ,ih,pow_two,← Real.exp_add,pow_succ]
    congr 1
    ring

/-- The sharp square bound becomes the all-depth L² budget used by #143. -/
theorem actual_norm_budget (i m b : ℕ) (lambda : ℝ) (hl : 0 ≤ lambda) :
    Real.sqrt (pathExpect i m m b (Real.exp (-lambda))
      (fun l => (prob (levelTilt i (Real.exp (-lambda)))*(l:ℝ))^2)) ≤
      7/8+(45/32)*Real.exp (-lambda*(2:ℝ)^i/2)+
        (1/2)*Real.exp (-lambda*(2:ℝ)^i) := by
  have hz := Real.exp_pos (-lambda)
  have hhi : Real.exp (-lambda) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  cases i with
  | zero =>
    have h := (conditional_scaled_all m m b le_rfl _ hz hhi).2
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0)] at h
    change Real.sqrt (conditional m m b (Real.exp (-lambda))
      (fun l => (prob (Real.exp (-lambda))*(l:ℝ))^2)) ≤ _
    have hs : Real.sqrt (conditional m m b (Real.exp (-lambda))
        (fun l => (prob (Real.exp (-lambda))*(l:ℝ))^2)) ≤ 7/8 := by
      calc
        _ ≤ Real.sqrt ((7/8:ℝ)^2) := Real.sqrt_le_sqrt (by linarith only [h])
        _ = _ := by rw [Real.sqrt_sq (by norm_num : 0 ≤ (7/8:ℝ))]
    exact hs.trans (by
      have hpos1 := Real.exp_pos (-lambda*(2:ℝ)^0/2)
      have hpos2 := Real.exp_pos (-lambda*(2:ℝ)^0)
      have hnon : 0 ≤ (45/32)*Real.exp (-lambda*(2:ℝ)^0/2) +
        (1/2)*Real.exp (-lambda*(2:ℝ)^0) :=
        add_nonneg (mul_nonneg (by norm_num) hpos1.le) (mul_nonneg (by norm_num) hpos2.le)
      linarith)
  | succ i =>
    have h := actual_large_stride_square i m b (Real.exp (-lambda)) hz hhi
    rw [tilt_exp i lambda] at h
    have he1 : -lambda*(2:ℝ)^i = -lambda*(2:ℝ)^(i+1)/2 := by rw [pow_succ]; ring
    have he2 : (Real.exp (-lambda*(2:ℝ)^i))^2 = Real.exp (-lambda*(2:ℝ)^(i+1)) := by
      rw [pow_two,← Real.exp_add,pow_succ]
      congr 1
      ring
    rw [he2,he1] at h
    calc
      _ ≤ Real.sqrt ((7/8+(45/32)*Real.exp (-lambda*(2:ℝ)^(i+1)/2)+
        Real.exp (-lambda*(2:ℝ)^(i+1))/2)^2) := Real.sqrt_le_sqrt h
      _ = _ := by rw [Real.sqrt_sq (by positivity)]; ring

/-- Elementary dyadic exponential telescope; no improper integral. -/
lemma exp_tangent_step (t : ℝ) :
    t*Real.exp (-t) ≤ 2*(Real.exp (-t/2)-Real.exp (-t)) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t/2)) (Real.exp_pos (-t)).le
  rw [← Real.exp_add,show t/2+ -t = -t/2 by ring] at h
  nlinarith only [h]

theorem exp_dyadic_sum (d : ℕ) (a : ℝ) (ha : 0 < a) :
    (∑ i ∈ range d, (2:ℝ)^i*Real.exp (-a*(2:ℝ)^i)) ≤ 2/a := by
  have h : ∀ n : ℕ, (∑ i ∈ range n, a*((2:ℝ)^i*Real.exp (-a*(2:ℝ)^i))) ≤
      2*(Real.exp (-a/2)-Real.exp (-a*(2:ℝ)^n/2)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hnext : -a*(2:ℝ)^(n+1)/2 = -(a*(2:ℝ)^n) := by
        rw [pow_succ]
        ring
      have he2 : -(a*(2:ℝ)^n) = -a*(2:ℝ)^n := by ring
      rw [hnext, he2]
      have hterm : a*((2:ℝ)^n*Real.exp (-a*(2:ℝ)^n)) =
          a*(2:ℝ)^n*Real.exp (-a*(2:ℝ)^n) := by ring
      rw [hterm]
      have ht := exp_tangent_step (a*(2:ℝ)^n)
      have he1 : (-(a*(2:ℝ)^n))/2 = -a*(2:ℝ)^n/2 := by ring
      rw [he1, he2] at ht
      nlinarith only [ih,ht]
  have hle : Real.exp (-a/2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp := Real.exp_pos (-a*(2:ℝ)^d/2)
  have hs := h d
  rw [← Finset.mul_sum] at hs
  apply (le_div_iff₀ ha).2
  nlinarith only [hs,hle,hp]

/-- Sum of actual marginal L² norms over the low-stride prefix. This is
the input to the joint mean-displacement inequality, with the exact
53/4 constant of the aggregate saddle route. -/
theorem actual_low_mean_budget (d m b : ℕ) (lambda : ℝ) (hl : 0 < lambda) :
    (∑ i ∈ range d, 2*(2:ℝ)^i*
      Real.sqrt (pathExpect i m m b (Real.exp (-lambda))
        (fun l => (prob (levelTilt i (Real.exp (-lambda)))*(l:ℝ))^2))) ≤
      (7/4)*(∑ i ∈ range d, (2:ℝ)^i)+(53/4)/lambda := by
  have h := Finset.sum_le_sum (s := range d) (fun i (_ : i ∈ range d) =>
    mul_le_mul_of_nonneg_left (actual_norm_budget i m b lambda hl.le)
      (show 0 ≤ 2*(2:ℝ)^i by positivity))
  have he : (∑ i ∈ range d, 2*(2:ℝ)^i*
      (7/8+(45/32)*Real.exp (-lambda*(2:ℝ)^i/2)+
        (1/2)*Real.exp (-lambda*(2:ℝ)^i))) =
      (7/4)*(∑ i ∈ range d, (2:ℝ)^i)+
      (45/16)*(∑ i ∈ range d, (2:ℝ)^i*Real.exp (-(lambda/2)*(2:ℝ)^i))+
      (∑ i ∈ range d, (2:ℝ)^i*Real.exp (-lambda*(2:ℝ)^i)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -(lambda/2)*(2:ℝ)^i = -lambda*(2:ℝ)^i/2 by ring]
    ring
  rw [he] at h
  have h1 := exp_dyadic_sum d (lambda/2) (by positivity)
  have h2 := exp_dyadic_sum d lambda hl
  have h3 : 2/(lambda/2) = 4/lambda := by field_simp [ne_of_gt hl] <;> ring
  rw [h3] at h1
  linarith only [h,h1,h2,show (53/4:ℝ)/lambda = (45/16)*(4/lambda)+2/lambda by ring]

/-- The absolute variance-displacement low-stride payment uses the actual
first moments, with no assumptions on the joint lag correlation. -/
theorem actual_low_variance_budget (d m b : ℕ) (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    (∑ i ∈ range d, 4*((2:ℝ)^i)^2*
      pathExpect i m m b z (fun l => prob (levelTilt i z)*(l:ℝ))) ≤
      6*(∑ i ∈ range d, ((2:ℝ)^i)^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ 4*((2:ℝ)^i)^2*(3/2) :=
      mul_le_mul_of_nonneg_left (actual_scaled_lag_moments i m b z hz hhi).1 (by positivity)
    _ = _ := by ring


lemma path_const' (i m b : ℕ) (z : ℝ) (hz : 0 ≤ z) (C : ℝ) :
    pathExpect i m m b z (fun _ => C) = C := by
  simpa only [zero_mul,zero_add] using
    path_linear i m m b le_rfl z hz (fun _ => 0) (fun _ => 0) 0 0 C

lemma level_capacity (i m : ℕ) : levelRow i m * 2^i ≤ m := by
  induction i generalizing m with
  | zero => simp [levelRow]
  | succ i ih =>
    change levelRow i (m/2)*2^(i+1) ≤ m
    rw [pow_succ,← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right 2 (ih (m/2))).trans (by omega)

lemma prob_le_tilt (z : ℝ) (hz : 0 ≤ z) : prob z ≤ z := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+z by positivity)).2
  nlinarith only [sq_nonneg z]

/-- At high strides the finite capacity gives a deterministic estimate,
not a stochastic moment assumption. -/
theorem capacity_moments (i m b : ℕ) (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    pathExpect i m m b z (fun l => prob (levelTilt i z)*(l:ℝ)) ≤
      levelTilt i z*(levelRow i m:ℝ) ∧
    Real.sqrt (pathExpect i m m b z (fun l => (prob (levelTilt i z)*(l:ℝ))^2)) ≤
      levelTilt i z*(levelRow i m:ℝ) := by
  let t := levelTilt i z
  let C := t*(levelRow i m:ℝ)
  have ht : 0 < t := (tilt_all i z hz hhi).1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : ∀ l ≤ levelRow i m, prob t*(l:ℝ) ≤ C := by
    intro l hl
    calc
      _ ≤ t*(l:ℝ) := mul_le_mul_of_nonneg_right (prob_le_tilt t ht.le) (by positivity)
      _ ≤ C := mul_le_mul_of_nonneg_left (by exact_mod_cast hl) ht.le
  constructor
  · have h := path_mono i m m b le_rfl z hz.le (fun l => prob t*(l:ℝ))
      (fun _ => C) hp
    rw [path_const' i m b z hz.le] at h
    exact h
  · have h := path_mono i m m b le_rfl z hz.le (fun l => (prob t*(l:ℝ))^2)
      (fun _ => C^2) (fun l hl =>
        pow_le_pow_left₀ (mul_nonneg (prob_nonneg t ht.le) (by positivity)) (hp l hl) 2)
    rw [path_const' i m b z hz.le] at h
    calc
      _ ≤ Real.sqrt (C^2) := Real.sqrt_le_sqrt h
      _ = C := Real.sqrt_sq hC

lemma dyadic_exp_succ (i : ℕ) (a : ℝ) :
    Real.exp (-a*(2:ℝ)^(i+1)) = (Real.exp (-a*(2:ℝ)^i))^2 := by
  rw [pow_succ,pow_two,← Real.exp_add]
  congr 1
  ring

lemma exp_cut_all (i : ℕ) (a : ℝ) (hcut : Real.exp (-a) ≤ 1/4) :
    Real.exp (-a*(2:ℝ)^i) ≤ 1/4 := by
  induction i with
  | zero => simpa using hcut
  | succ i ih =>
    rw [dyadic_exp_succ]
    have hp := Real.exp_pos (-a*(2:ℝ)^i)
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr ih),ih]

lemma finite_decay_sum (f : ℕ → ℝ) (d : ℕ)
    (hf : ∀ i, 0 ≤ f i) (hdec : ∀ i, f (i+1) ≤ f i/2) :
    (∑ i ∈ range d, f i) ≤ 2*f 0 := by
  have h : ∀ n : ℕ, (∑ i ∈ range n, f i) ≤ 2*(f 0-f n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,hdec n]
  linarith only [h d,hf d]

theorem exp_high_sum (h : ℕ) (a : ℝ) (hcut : Real.exp (-a) ≤ 1/4) :
    (∑ i ∈ range h, Real.exp (-a*(2:ℝ)^i)) ≤ 2*Real.exp (-a) := by
  have hsum := finite_decay_sum (fun i => Real.exp (-a*(2:ℝ)^i)) h
    (fun _ => (Real.exp_pos _).le) (by
      intro i
      rw [dyadic_exp_succ]
      have hc := exp_cut_all i a hcut
      have hp := Real.exp_pos (-a*(2:ℝ)^i)
      nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hc),hp.le])
  simpa using hsum

theorem exp_high_weighted_sum (h : ℕ) (a : ℝ) (hcut : Real.exp (-a) ≤ 1/4) :
    (∑ i ∈ range h, (2:ℝ)^i*Real.exp (-a*(2:ℝ)^i)) ≤ 2*Real.exp (-a) := by
  have hsum := finite_decay_sum (fun i => (2:ℝ)^i*Real.exp (-a*(2:ℝ)^i)) h
    (fun _ => by positivity) (by
      intro i
      rw [dyadic_exp_succ,pow_succ]
      have hc := exp_cut_all i a hcut
      have hp := Real.exp_pos (-a*(2:ℝ)^i)
      have he : 2*(Real.exp (-a*(2:ℝ)^i))^2 ≤ Real.exp (-a*(2:ℝ)^i)/2 := by
        nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hc)]
      have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^i by positivity)
      linarith only [hh])
  simpa using hsum

lemma low_mean_point_capacity (i m b : ℕ) (lambda : ℝ) (hl : 0 < lambda) :
    2*(2:ℝ)^i*Real.sqrt (pathExpect i m m b (Real.exp (-lambda))
      (fun l => (prob (levelTilt i (Real.exp (-lambda)))*(l:ℝ))^2)) ≤
      2*(m:ℝ)*Real.exp (-lambda*(2:ℝ)^i) := by
  have hz := Real.exp_pos (-lambda)
  have hhi : Real.exp (-lambda) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h := (capacity_moments i m b _ hz hhi).2
  have h' := h.trans_eq (congrArg (fun t : ℝ => t*(levelRow i m:ℝ)) (tilt_exp i lambda))
  have hc : (levelRow i m:ℝ)*(2:ℝ)^i ≤ m := by exact_mod_cast level_capacity i m
  calc
    _ ≤ 2*(2:ℝ)^i*(Real.exp (-lambda*(2:ℝ)^i)*(levelRow i m:ℝ)) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = (2*Real.exp (-lambda*(2:ℝ)^i))*((levelRow i m:ℝ)*(2:ℝ)^i) := by ring
    _ ≤ (2*Real.exp (-lambda*(2:ℝ)^i))*(m:ℝ) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

lemma low_variance_point_capacity (i m b : ℕ) (lambda : ℝ) (hl : 0 < lambda) :
    4*((2:ℝ)^i)^2*pathExpect i m m b (Real.exp (-lambda))
      (fun l => prob (levelTilt i (Real.exp (-lambda)))*(l:ℝ)) ≤
      4*(m:ℝ)*(2:ℝ)^i*Real.exp (-lambda*(2:ℝ)^i) := by
  have hz := Real.exp_pos (-lambda)
  have hhi : Real.exp (-lambda) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h := (capacity_moments i m b _ hz hhi).1
  have h' := h.trans_eq (congrArg (fun t : ℝ => t*(levelRow i m:ℝ)) (tilt_exp i lambda))
  have hc : (levelRow i m:ℝ)*(2:ℝ)^i ≤ m := by exact_mod_cast level_capacity i m
  calc
    _ ≤ 4*((2:ℝ)^i)^2*(Real.exp (-lambda*(2:ℝ)^i)*(levelRow i m:ℝ)) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = (4*(2:ℝ)^i*Real.exp (-lambda*(2:ℝ)^i))*((levelRow i m:ℝ)*(2:ℝ)^i) := by ring
    _ ≤ (4*(2:ℝ)^i*Real.exp (-lambda*(2:ℝ)^i))*(m:ℝ) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- Arbitrarily many high strides, including the absent levels.
The bounds follow from the actual capacity and finite geometric decay. -/
theorem actual_high_mean_budget (d h m b : ℕ) (lambda : ℝ) (hl : 0 < lambda)
    (hcut : Real.exp (-lambda*(2:ℝ)^d) ≤ 1/4) :
    (∑ i ∈ range h, 2*(2:ℝ)^(d+i)*
      Real.sqrt (pathExpect (d+i) m m b (Real.exp (-lambda))
        (fun l => (prob (levelTilt (d+i) (Real.exp (-lambda)))*(l:ℝ))^2))) ≤
      4*(m:ℝ)*Real.exp (-lambda*(2:ℝ)^d) := by
  calc
    _ ≤ ∑ i ∈ range h, 2*(m:ℝ)*Real.exp (-lambda*(2:ℝ)^(d+i)) :=
      Finset.sum_le_sum (fun i _ => low_mean_point_capacity (d+i) m b lambda hl)
    _ = 2*(m:ℝ)*(∑ i ∈ range h, Real.exp (-(lambda*(2:ℝ)^d)*(2:ℝ)^i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add,show -lambda*((2:ℝ)^d*(2:ℝ)^i) =
        -(lambda*(2:ℝ)^d)*(2:ℝ)^i by ring]
    _ ≤ 2*(m:ℝ)*(2*Real.exp (-(lambda*(2:ℝ)^d))) :=
      mul_le_mul_of_nonneg_left (exp_high_sum h _ (by simpa only [neg_mul] using hcut)) (by positivity)
    _ = _ := by rw [neg_mul]; ring

theorem actual_high_variance_budget (d h m b : ℕ) (lambda : ℝ) (hl : 0 < lambda)
    (hcut : Real.exp (-lambda*(2:ℝ)^d) ≤ 1/4) :
    (∑ i ∈ range h, 4*((2:ℝ)^(d+i))^2*pathExpect (d+i) m m b (Real.exp (-lambda))
      (fun l => prob (levelTilt (d+i) (Real.exp (-lambda)))*(l:ℝ))) ≤
      8*(m:ℝ)*(2:ℝ)^d*Real.exp (-lambda*(2:ℝ)^d) := by
  calc
    _ ≤ ∑ i ∈ range h, 4*(m:ℝ)*(2:ℝ)^(d+i)*Real.exp (-lambda*(2:ℝ)^(d+i)) :=
      Finset.sum_le_sum (fun i _ => low_variance_point_capacity (d+i) m b lambda hl)
    _ = (4*(m:ℝ)*(2:ℝ)^d)*(∑ i ∈ range h,
      (2:ℝ)^i*Real.exp (-(lambda*(2:ℝ)^d)*(2:ℝ)^i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add,show -lambda*((2:ℝ)^d*(2:ℝ)^i) =
        -(lambda*(2:ℝ)^d)*(2:ℝ)^i by ring]
      ring
    _ ≤ (4*(m:ℝ)*(2:ℝ)^d)*(2*Real.exp (-(lambda*(2:ℝ)^d))) :=
      mul_le_mul_of_nonneg_left (exp_high_weighted_sum h _ (by simpa only [neg_mul] using hcut)) (by positivity)
    _ = _ := by rw [neg_mul]; ring

#print axioms actual_high_mean_budget
#print axioms actual_high_variance_budget

#print axioms actual_scaled_lag_moments
#print axioms actual_large_stride_square
#print axioms exp_dyadic_sum
#print axioms actual_low_mean_budget
#print axioms actual_low_variance_budget

end AllTiltDisplacement
end Swarm.BBFM7.SourcePathKernel
