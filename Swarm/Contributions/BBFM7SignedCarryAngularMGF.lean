import Swarm.Contributions.BBFM7AngularLossSource

/-! Signed carry cancellation for the literal angular-loss MGF.
Unlike the nonnegative-charge construction, negative pair-minus-merge
rates cancel future positive slopes. The centered positive-part
potential is necessary: an upper bound on the ordinary signed MGF
alone does not justify the clipped adverse phase payment. -/
namespace Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss.AngularMGF.SignedCarry

open Finset
open Swarm.BBFM7.SourcePathKernel.JointFourier
open Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
noncomputable section

/-- Saturate a negative charge only when its backward slope would
become negative. Later cancellation is performed before earlier
cancellation. No extra denominator guard is introduced. -/
def cancel : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _ => fun _ => 0
  | d+1, c => fun i => match i with
    | 0 => max (c 0) (-(slope d (cancel d (fun j => c (j+1))))/2)
    | j+1 => cancel d (fun k => c (k+1)) j

def SignedGuard : ℕ → ℝ → ℝ → (ℕ → ℝ) → Prop
  | 0, _, _, _ => True
  | d+1, z, a2, c =>
    0 ≤ slope (d+1) c ∧ a2*slope (d+1) c < 1-rho z ∧
      SignedGuard d (z^2) a2 (fun i => c (i+1))

theorem cancel_slope_bounds (d : ℕ) (c : ℕ → ℝ) :
    0 ≤ slope d (cancel d c) ∧
      slope d (cancel d c) ≤ slope d (fun i => max 0 (c i)) := by
  induction d generalizing c with
  | zero => simp [slope]
  | succ d ih =>
    let cs : ℕ → ℝ := fun i => c (i+1)
    let T := slope d (cancel d cs)
    let V := slope d (fun i => max 0 (cs i))
    have ht := ih cs
    change 0 ≤ max (c 0) (-T/2)+T/2 ∧
      max (c 0) (-T/2)+T/2 ≤ max 0 (c 0)+V/2
    constructor
    · linarith only [le_max_right (c 0) (-T/2)]
    · have hmax : max (c 0) (-T/2) ≤ max 0 (c 0) := by
        apply max_le
        · exact le_max_right _ _
        · exact (show -T/2 ≤ 0 by linarith only [ht.1]).trans (le_max_left _ _)
      linarith only [hmax, ht.2]

/-- The original positive-charge denominator guards imply the
signed guards, at every suffix of the dyadic path. -/
theorem cancel_guard (d : ℕ) (z a2 : ℝ) (c : ℕ → ℝ)
    (ha : 0 ≤ a2) (hg : Guard d z a2 (fun i => max 0 (c i))) :
    SignedGuard d z a2 (cancel d c) := by
  induction d generalizing z c with
  | zero => trivial
  | succ d ih =>
    rcases hg with ⟨_, hden, htail⟩
    have hs := cancel_slope_bounds (d+1) c
    refine ⟨hs.1, (mul_le_mul_of_nonneg_left hs.2 ha).trans_lt hden, ?_⟩
    exact ih (z^2) (fun i => c (i+1)) htail

private lemma fraction_mono (r a2 x y : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a2) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : a2*y < 1-r) :
    r*x/(1-r-a2*x) ≤ r*y/(1-r-a2*y) := by
  have hdy : 0 < 1-r-a2*y := by linarith
  have hde : 1-r-a2*y ≤ 1-r-a2*x := by
    linarith only [mul_le_mul_of_nonneg_left hxy ha]
  have hdx : 0 < 1-r-a2*x := hdy.trans_le hde
  calc
    _ ≤ r*x/(1-r-a2*y) :=
      div_le_div_of_nonneg_left (mul_nonneg hr hx) hdy hde
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hr) hdy.le

/-- The new deterministic loss budget never exceeds the old budget
for the same reference rates and selected positive charges. -/
theorem cancel_budget_le (d : ℕ) (z a2 : ℝ) (c : ℕ → ℝ)
    (ha : 0 ≤ a2) (hg : Guard d z a2 (fun i => max 0 (c i))) :
    budget d z a2 (cancel d c) ≤ budget d z a2 (fun i => max 0 (c i)) := by
  induction d generalizing z c with
  | zero => simp [budget]
  | succ d ih =>
    rcases hg with ⟨_, hd, htail⟩
    let cs : ℕ → ℝ := fun i => c (i+1)
    have hs := cancel_slope_bounds (d+1) c
    have ht := cancel_slope_bounds d cs
    have hb := ih (z^2) cs htail
    have hf := fraction_mono (rho z) a2 (slope (d+1) (cancel (d+1) c))
      (slope (d+1) (fun i => max 0 (c i))) (rho_nonneg z) ha hs.1 hs.2 hd
    change budget d (z^2) a2 (cancel d cs) + slope d (cancel d cs)/2 +
      rho z * slope (d+1) (cancel (d+1) c) /
        (1-rho z-a2*slope (d+1) (cancel (d+1) c)) ≤
      budget d (z^2) a2 (fun i => max 0 (cs i)) +
        slope d (fun i => max 0 (cs i))/2 +
      rho z * slope (d+1) (fun i => max 0 (c i)) /
        (1-rho z-a2*slope (d+1) (fun i => max 0 (c i)))
    linarith only [hb, ht.2, hf]

/-- Saturation only increases the raw charge, so it preserves each
deterministic original/merged angular-rate inequality. -/
theorem cancel_rates (d : ℕ) (z w theta : ℝ) (r c : ℕ → ℝ)
    (h : Rates d z w theta r c) :
    Rates d z w theta r (cancel d c) := by
  induction d generalizing z w r c with
  | zero => trivial
  | succ d ih =>
    rcases h with ⟨ho, hm, ht⟩
    refine ⟨ho, ?_, ih (z^2) (2*w) (fun i => r (i+1)) (fun i => c (i+1)) ht⟩
    exact (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (le_max_left (c 0)
        (-(slope d (cancel d (fun j => c (j+1))))/2)) (r 0))
      (sq_nonneg theta)).trans hm

private lemma conditional_support_mono (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 ≤ z) (f g : ℕ → ℝ)
    (h : ∀ l, m-a ≤ l → l ≤ m → f l ≤ g l) :
    conditional m a b z f ≤ conditional m a b z g := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (normalizer_pos m a b ha z hz).le
  unfold weighted
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (h (m-a+i) (by omega) (by omega))
    (excessWeight_nonneg m a b z hz i)

private theorem conditional_centered_exp_cap (m a b : ℕ) (ha : a ≤ m)
    (z t a2 T : ℝ) (hz : 0 < z) (ht : 0 ≤ t) (hta : t ≤ a2)
    (hT : 0 ≤ T) (hg : a2*T < 1-rho z) :
    conditional m a b z (fun l => Real.exp (t*T*((l:ℝ)-((m-a:ℕ):ℝ)))) ≤
      Real.exp (t*(rho z*T/(1-rho z-a2*T))) := by
  have he : (fun l : ℕ => Real.exp (t*T*((l:ℝ)-((m-a:ℕ):ℝ)))) =
      fun l : ℕ => Real.exp (-t*T*((m-a:ℕ):ℝ))*Real.exp (t*T*(l:ℝ)) := by
    funext l
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, conditional_scale_local m a b ha z hz.le]
  calc
    _ ≤ Real.exp (-t*T*((m-a:ℕ):ℝ)) *
      Real.exp (t*T*((m-a:ℕ):ℝ)+t*(rho z*T/(1-rho z-a2*T))) :=
        mul_le_mul_of_nonneg_left (conditional_exp_cap m a b ha z t a2 T
          hz ht hta hT hg) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Crucial signed positive-part estimate. The induction centers at
the actual forced lag, rather than clipping the layer charges.
This controls the positive part of the total signed loss, not just
the ordinary MGF of a possibly negative random variable. -/
theorem centered_joint_exp_cap (d m a b : ℕ) (ha : a ≤ m)
    (z t a2 : ℝ) (c : ℕ → ℝ) (hz : 0 < z) (ht : 0 ≤ t)
    (hta : t ≤ a2) (hg : SignedGuard d z a2 c) :
    jointExpect d m a b z
      (fun l => Real.exp (t*max 0 (loss d c l-slope d c*((m-a:ℕ):ℝ)))) ≤
      Real.exp (t*budget d z a2 c) := by
  induction d generalizing m a b z c with
  | zero => simp [jointExpect, loss, slope, budget]
  | succ d ih =>
    rcases hg with ⟨hU, hden, htail⟩
    let cs : ℕ → ℝ := fun i => c (i+1)
    let T := slope d cs
    let U := slope (d+1) c
    let K := budget d (z^2) a2 cs
    let f : ℝ := ((m-a:ℕ):ℝ)
    have hU0 : 0 ≤ U := hU
    have hT : 0 ≤ T := by
      cases d with
      | zero => simp [T, slope]
      | succ j => exact htail.1
    have hUeq : U = c 0+T/2 := rfl
    have hz2 : 0 < z^2 := by positivity
    rw [jointExpect]
    have hstep : ∀ l, m-a ≤ l → l ≤ m →
        jointExpect d (m/2) ((m-l)/2) 0 (z^2)
          (fun tail => Real.exp (t*max 0
            (loss (d+1) c (consLag l tail)-U*f))) ≤
        Real.exp (t*(K+T/2))*Real.exp (t*U*((l:ℝ)-f)) := by
      intro l hlf hl
      let g : ℝ := ((m/2-(m-l)/2:ℕ):ℝ)
      have hlf' : f ≤ (l:ℝ) := by dsimp [f]; exact_mod_cast hlf
      have hn : 2*(m/2-(m-l)/2) ≤ l+1 := by omega
      have hnr : 2*g ≤ (l:ℝ)+1 := by dsimp [g]; exact_mod_cast hn
      have hcarry : T*g ≤ T*((l:ℝ)+1)/2 := by
        have h := mul_le_mul_of_nonneg_left hnr hT
        nlinarith only [h]
      have haux : 0 ≤ T/2+U*((l:ℝ)-f) :=
        add_nonneg (div_nonneg hT (by norm_num)) (mul_nonneg hU0 (sub_nonneg.mpr hlf'))
      let F : (ℕ → ℕ) → ℝ := fun tail =>
        Real.exp (t*max 0 (loss d cs tail-T*g))
      have hp : ∀ tail : ℕ → ℕ,
          Real.exp (t*max 0 (loss (d+1) c (consLag l tail)-U*f)) ≤
          Real.exp (t*(T/2+U*((l:ℝ)-f)))*F tail := by
        intro tail
        dsimp [F]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmax : max 0 (loss (d+1) c (consLag l tail)-U*f) ≤
            T/2+U*((l:ℝ)-f)+max 0 (loss d cs tail-T*g) := by
          apply max_le
          · exact add_nonneg haux (le_max_left _ _)
          · change c 0*(l:ℝ)+loss d cs tail-U*f ≤ _
            have hh := le_max_right 0 (loss d cs tail-T*g)
            rw [hUeq]
            nlinarith only [hcarry, hh]
        have hh := mul_le_mul_of_nonneg_left hmax ht
        linarith only [hh]
      have hmono := joint_mono d (m/2) ((m-l)/2) 0 (by omega) (z^2)
        (sq_nonneg z) _ _ hp
      rw [joint_scale d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)] at hmono
      have hchild : jointExpect d (m/2) ((m-l)/2) 0 (z^2) F ≤
          Real.exp (t*K) := ih (m/2) ((m-l)/2) 0 (by omega) (z^2) cs hz2 htail
      calc
        _ ≤ Real.exp (t*(T/2+U*((l:ℝ)-f)))*jointExpect d (m/2) ((m-l)/2) 0 (z^2) F := hmono
        _ ≤ Real.exp (t*(T/2+U*((l:ℝ)-f)))*Real.exp (t*K) :=
          mul_le_mul_of_nonneg_left hchild (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hh := conditional_support_mono m a b ha z hz.le _ _ hstep
    rw [conditional_scale_local m a b ha z hz.le] at hh
    have hl := conditional_centered_exp_cap m a b ha z t a2 U hz ht hta hU0 hden
    refine hh.trans ?_
    calc
      _ ≤ Real.exp (t*(K+T/2))*Real.exp (t*(rho z*U/(1-rho z-a2*U))) :=
        mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        change t*(K+T/2)+t*(rho z*U/(1-rho z-a2*U)) =
          t*(K+T/2+rho z*U/(1-rho z-a2*U))
        ring

theorem actual_positive_loss_exp_cap (d m : ℕ) (z t a2 : ℝ)
    (c : ℕ → ℝ) (hz : 0 < z) (ht : 0 ≤ t) (hta : t ≤ a2)
    (hg : SignedGuard d z a2 c) :
    jointExpect d m m 0 z (fun l => Real.exp (t*max 0 (loss d c l))) ≤
      Real.exp (t*budget d z a2 c) := by
  simpa using centered_joint_exp_cap d m m 0 le_rfl z t a2 c hz ht hta hg

/-- The same literal clipped-payoff bound as the positive-charge
method, but now with the smaller signed carry budget. -/
theorem signed_clipped_payment (d m : ℕ) (z t a2 R : ℝ) (c : ℕ → ℝ)
    (A P : (ℕ → ℕ) → ℝ) (hz : 0 < z) (ht : 0 ≤ t) (hta : t ≤ a2)
    (hg : SignedGuard d z a2 c)
    (hP : ∀ l, CapOK d m l → 0 ≤ P l)
    (hA : ∀ l, CapOK d m l → A l ≤ Real.exp (-R*t+t*loss d c l)) :
    jointExpect d m m 0 z (fun l => A l*min 2 (P l)) ≤
      Real.exp (-R*t)*jointExpect d m m 0 z P +
        2*budget d z a2 c*t*Real.exp (-(R-budget d z a2 c)*t) := by
  let E := Real.exp (-R*t)
  let B : (ℕ → ℕ) → ℝ := fun l => Real.exp (t*max 0 (loss d c l))
  let K := budget d z a2 c
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hp : ∀ l, CapOK d m l →
      A l*min 2 (P l) ≤ E*P l+(2*E)*B l+(-2*E) := by
    intro l hl
    have hb : 1 ≤ B l := by
      dsimp [B]
      simpa only [Real.exp_zero] using
        Real.exp_le_exp.mpr (mul_nonneg ht (le_max_left 0 (loss d c l)))
    have hu : A l ≤ E*B l := by
      refine (hA l hl).trans ?_
      dsimp [E, B]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_max_right 0 (loss d c l)) ht) (-R*t))
    have hmin : 0 ≤ min 2 (P l) := le_min (by norm_num) (hP l hl)
    calc
      _ ≤ E*B l*min 2 (P l) := mul_le_mul_of_nonneg_right hu hmin
      _ = E*min 2 (P l)+(E*(B l-1))*min 2 (P l) := by ring
      _ ≤ E*P l+(E*(B l-1))*2 := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hE)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hE (by linarith)))
      _ = _ := by ring
  have hh := joint_mono_cap d m m 0 le_rfl z hz.le _ _ hp
  rw [joint_linear d m m 0 le_rfl z hz.le P B E (2*E) (-2*E)] at hh
  have hm : jointExpect d m m 0 z B ≤ Real.exp (t*K) :=
    actual_positive_loss_exp_cap d m z t a2 c hz ht hta hg
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*E by positivity)
  have hx := mul_le_mul_of_nonneg_left (exp_sub_one_le (t*K))
    (show 0 ≤ 2*E by positivity)
  calc
    _ ≤ E*jointExpect d m m 0 z P+(2*E)*jointExpect d m m 0 z B+(-2*E) := hh
    _ ≤ E*jointExpect d m m 0 z P+2*E*(Real.exp (t*K)-1) := by linarith only [hm']
    _ ≤ E*jointExpect d m m 0 z P+2*E*(t*K*Real.exp (t*K)) := by linarith only [hx]
    _ = _ := by
      change E*jointExpect d m m 0 z P+2*E*(t*K*Real.exp (t*K)) =
        E*jointExpect d m m 0 z P+2*K*t*Real.exp (-(R-K)*t)
      rw [show -(R-K)*t = -R*t+t*K by ring, Real.exp_add]
      dsimp [E]
      ring

/-- Literal source modulus and signed-polar payment. The old guard
on positive charges is sufficient; there is no extra stochastic
assumption or signed MGF supplied by the caller. -/
theorem actual_signed_modulus_clipped_payment (d m : ℕ) (z theta a2 : ℝ)
    (r c : ℕ → ℝ) (P : (ℕ → ℕ) → ℝ)
    (hz : 0 < z) (ha : theta^2 ≤ a2)
    (hg : Guard d z a2 (fun i => max 0 (c i)))
    (hr : Rates d z 1 theta r c)
    (hp : ∀ l, CapOK d m l → 0 ≤ P l) :
    jointExpect d m m 0 z
      (fun l => ‖charProduct d m z (centeredPoint z theta) l‖*min 2 (P l)) ≤
      Real.exp (-(reserve d m r)*theta^2)*jointExpect d m m 0 z P +
        2*budget d z a2 (cancel d c)*theta^2*
          Real.exp (-(reserve d m r-budget d z a2 (cancel d c))*theta^2) := by
  have hg' := cancel_guard d z a2 c ((sq_nonneg theta).trans ha) hg
  have hr' := cancel_rates d z 1 theta r c hr
  exact signed_clipped_payment d m z (theta^2) a2 (reserve d m r)
    (cancel d c) _ P hz (sq_nonneg theta) ha hg' hp
    (fun l hl => actual_modulus_rate d m z theta r (cancel d c) l hz.le hl hr')

end
#print axioms cancel_budget_le
#print axioms centered_joint_exp_cap
#print axioms actual_signed_modulus_clipped_payment
end Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss.AngularMGF.SignedCarry
