import Swarm.Contributions.BBFM7AggregateLoss
import Swarm.Contributions.BBFM7ActualCenteredBits

/-! Backward contraction of angular loss under the literal dyadic path law.
The geometric bound is applied conditionally at each level; no independent
replacement of the lag law, no bad-event probability, and no depth cutoff. -/

namespace Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss.AngularMGF
open Finset
open Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
noncomputable section

def loss : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → ℝ
  | 0, _, _ => 0
  | d+1, c, l => c 0 * (l 0 : ℝ) + loss d (fun i => c (i+1)) (fun i => l (i+1))

def slope : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | d+1, c => c 0 + slope d (fun i => c (i+1))/2

def budget : ℕ → ℝ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | d+1, z, a2, c =>
    budget d (z^2) a2 (fun i => c (i+1)) +
      slope d (fun i => c (i+1))/2 +
      rho z * slope (d+1) c / (1-rho z-a2*slope (d+1) c)

def Guard : ℕ → ℝ → ℝ → (ℕ → ℝ) → Prop
  | 0, _, _, _ => True
  | d+1, z, a2, c => 0 ≤ c 0 ∧ a2*slope (d+1) c < 1-rho z ∧
      Guard d (z^2) a2 (fun i => c (i+1))

lemma slope_nonneg (d : ℕ) (z a2 : ℝ) (c : ℕ → ℝ)
    (h : Guard d z a2 c) : 0 ≤ slope d c := by
  induction d generalizing z c with
  | zero => simp [slope]
  | succ d ih =>
    rcases h with ⟨hc, _, ht⟩
    exact add_nonneg hc (div_nonneg (ih _ _ ht) (by norm_num))

lemma loss_nonneg (d : ℕ) (z a2 : ℝ) (c : ℕ → ℝ)
    (h : Guard d z a2 c) (l : ℕ → ℕ) : 0 ≤ loss d c l := by
  induction d generalizing z c l with
  | zero => simp [loss]
  | succ d ih =>
    rcases h with ⟨hc, _, ht⟩
    exact add_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (ih _ _ ht _)

lemma budget_nonneg (d : ℕ) (z a2 : ℝ) (c : ℕ → ℝ)
    (h : Guard d z a2 c) : 0 ≤ budget d z a2 c := by
  induction d generalizing z c with
  | zero => simp [budget]
  | succ d ih =>
    have hs := slope_nonneg (d+1) z a2 c h
    rcases h with ⟨_, hd, ht⟩
    exact add_nonneg
      (add_nonneg (ih _ _ ht) (div_nonneg (slope_nonneg d _ _ _ ht) (by norm_num)))
      (div_nonneg (mul_nonneg (rho_nonneg z) hs) (by linarith))

lemma conditional_scale_local (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 ≤ z) (C : ℝ) (f : ℕ → ℝ) :
    conditional m a b z (fun l => C*f l) = C*conditional m a b z f := by
  simpa only [zero_mul, add_zero] using
    conditional_linear m a b ha z hz f f C 0 0

/-- The conditional excess MGF is controlled by a rational majorant
which is exactly one at zero frequency. -/
theorem conditional_exp_cap (m a b : ℕ) (ha : a ≤ m) (z t a2 T : ℝ)
    (hz : 0 < z) (ht : 0 ≤ t) (hta : t ≤ a2) (hT : 0 ≤ T)
    (hg : a2*T < 1-rho z) :
    conditional m a b z (fun l => Real.exp (t*T*(l:ℝ))) ≤
      Real.exp (t*T*((m-a:ℕ):ℝ) + t*(rho z*T/(1-rho z-a2*T))) := by
  let r := rho z
  let x := t*T
  let u := Real.exp x
  let w := excessWeight m a b z
  let n := a-b+1
  let W := weighted w (fun _ => 1) n
  let A := weighted w (fun i => u^i) n
  have hr : 0 ≤ r := rho_nonneg z
  have hx : 0 ≤ x := mul_nonneg ht hT
  have hxa : x ≤ a2*T := mul_le_mul_of_nonneg_right hta hT
  have hD0 : 0 < 1-r-a2*T := by dsimp [r]; linarith
  have hD : 0 < 1-r-x := by linarith
  have hx1 : x < 1 := by linarith
  have h1x : 0 < 1-x := by linarith
  have hu : 1 ≤ u := by
    dsimp [u]
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hx
  have hW : 0 < W := normalizer_pos m a b ha z hz.le
  have hA : 0 ≤ A := by
    dsimp [A, weighted]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg
      (excessWeight_nonneg m a b z hz.le i)
      (pow_nonneg (Real.exp_pos x).le i))
  have hm : (1-r*u)*A ≤ (1-r)*W := actual_excess_mgf m a b ha z u hz hu
  have hb : u*(1-x) ≤ 1 := (le_div_iff₀ h1x).mp (exp_upper_recip x hx1)
  have hc : 1-r-x ≤ (1-x)*(1-r*u) := by
    have h := mul_le_mul_of_nonneg_left hb hr
    linarith only [show r*(u*(1-x)) ≤ r by simpa using h,
      show (1-x)*(1-r*u)=1-x-r*(u*(1-x)) by ring]
  have hcross : (1-r-x)*A ≤ (1-x)*(1-r)*W := by
    calc
      _ ≤ ((1-x)*(1-r*u))*A := mul_le_mul_of_nonneg_right hc hA
      _ = (1-x)*((1-r*u)*A) := by ring
      _ ≤ (1-x)*((1-r)*W) := mul_le_mul_of_nonneg_left hm h1x.le
      _ = _ := by ring
  have hratio : A/W ≤ Real.exp (t*(r*T/(1-r-a2*T))) := by
    calc
      _ ≤ ((1-x)*(1-r))/(1-r-x) := by
        apply (div_le_div_iff₀ hW hD).2
        simpa only [mul_comm A (1-r-x)] using hcross
      _ = 1+r*x/(1-r-x) := by field_simp [ne_of_gt hD]; ring
      _ ≤ 1+r*x/(1-r-a2*T) := by
        apply add_le_add_right
        exact div_le_div_of_nonneg_left (mul_nonneg hr hx) hD0 (by linarith)
      _ = 1+t*(r*T/(1-r-a2*T)) := by dsimp [x]; ring
      _ ≤ _ := by
        have hle := Real.add_one_le_exp (t*(r*T/(1-r-a2*T)))
        linarith
  let C := Real.exp (t*T*((m-a:ℕ):ℝ))
  have he : (fun i : ℕ => Real.exp (t*T*((m-a+i:ℕ):ℝ))) =
      (fun i => C*u^i) := by
    funext i
    rw [Nat.cast_add, show t*T*(((m-a:ℕ):ℝ)+(i:ℝ)) =
      t*T*((m-a:ℕ):ℝ)+x*(i:ℝ) by dsimp [x]; ring,Real.exp_add]
    change C*Real.exp (x*(i:ℝ))=C*u^i
    congr 1
    rw [mul_comm x (i:ℝ),Real.exp_nat_mul]
  change weighted w (fun i => Real.exp (t*T*((m-a+i:ℕ):ℝ))) n / W ≤ _
  rw [he, weighted_scale, mul_div_assoc]
  calc
    C*(A/W) ≤ C*Real.exp (t*(r*T/(1-r-a2*T))) :=
      mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]

/-- The actual joint MGF, obtained by contracting the child carry before
charging the parent. The prefactor depends only on deterministic slopes
and the finite geometric ratios, not on m or the number of paths. -/
theorem joint_exp_cap (d m a b : ℕ) (ha : a ≤ m) (z t a2 : ℝ)
    (c : ℕ → ℝ) (hz : 0 < z) (ht : 0 ≤ t) (hta : t ≤ a2)
    (hg : Guard d z a2 c) :
    jointExpect d m a b z (fun l => Real.exp (t*loss d c l)) ≤
      Real.exp (t*(budget d z a2 c+slope d c*((m-a:ℕ):ℝ))) := by
  induction d generalizing m a b z c with
  | zero => simp [jointExpect, loss, budget, slope]
  | succ d ih =>
    have hU := slope_nonneg (d+1) z a2 c hg
    rcases hg with ⟨_, hmargin, htail⟩
    let cs : ℕ → ℝ := fun i => c (i+1)
    let T := slope d cs
    let U := slope (d+1) c
    let K := budget d (z^2) a2 cs
    have hT : 0 ≤ T := slope_nonneg d _ _ _ htail
    have hUeq : U = c 0+T/2 := rfl
    have hz2 : 0 < z^2 := by positivity
    rw [jointExpect]
    have hstep : ∀ l ≤ m,
        jointExpect d (m/2) ((m-l)/2) 0 (z^2)
          (fun tail => Real.exp (t*loss (d+1) c (consLag l tail))) ≤
        Real.exp (t*(K+T/2))*Real.exp (t*U*(l:ℝ)) := by
      intro l hl
      have he : (fun tail : ℕ → ℕ => Real.exp (t*loss (d+1) c (consLag l tail))) =
          fun tail => Real.exp (t*c 0*(l:ℝ))*Real.exp (t*loss d cs tail) := by
        funext tail
        change Real.exp (t*(c 0*(l:ℝ)+loss d cs tail)) = _
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, joint_scale d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)]
      have hc := ih (m/2) ((m-l)/2) 0 (by omega) (z^2) cs hz2 htail
      have hn : 2*(m/2-(m-l)/2) ≤ l+1 := by omega
      have hf : 2*((m/2-(m-l)/2:ℕ):ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hn
      have hf' : T*((m/2-(m-l)/2:ℕ):ℝ) ≤ T*((l:ℝ)+1)/2 := by
        have hh := mul_le_mul_of_nonneg_left hf hT
        nlinarith only [hh]
      calc
        _ ≤ Real.exp (t*c 0*(l:ℝ)) *
            Real.exp (t*(K+T*((m/2-(m-l)/2:ℕ):ℝ))) :=
          mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ Real.exp (t*(K+T/2))*Real.exp (t*U*(l:ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [hUeq]
          nlinarith only [mul_le_mul_of_nonneg_left hf' ht]
    have hh := conditional_mono m a b ha z hz.le _ _ hstep
    rw [conditional_scale_local m a b ha z hz.le] at hh
    have hlast := conditional_exp_cap m a b ha z t a2 U hz ht hta hU hmargin
    refine hh.trans ?_
    calc
      _ ≤ Real.exp (t*(K+T/2)) *
          Real.exp (t*U*((m-a:ℕ):ℝ)+t*(rho z*U/(1-rho z-a2*U))) :=
        mul_le_mul_of_nonneg_left hlast (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        change t*(K+T/2)+(t*U*((m-a:ℕ):ℝ)+t*(rho z*U/(1-rho z-a2*U))) =
          t*(K+T/2+rho z*U/(1-rho z-a2*U)+U*((m-a:ℕ):ℝ))
        ring

theorem actual_exp_cap (d m : ℕ) (z t a2 : ℝ) (c : ℕ → ℝ)
    (hz : 0 < z) (ht : 0 ≤ t) (hta : t ≤ a2) (hg : Guard d z a2 c) :
    jointExpect d m m 0 z (fun l => Real.exp (t*loss d c l)) ≤
      Real.exp (t*budget d z a2 c) := by
  simpa using joint_exp_cap d m m 0 le_rfl z t a2 c hz ht hta hg

lemma exp_sub_one_le (x : ℝ) : Real.exp x-1 ≤ x*Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x))
    (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith only [h]

/-- Pay the adverse clipped term without splitting the actual law into
good and bad paths. The only pathwise input is deterministic damping;
the stochastic loss is handled by the proved joint MGF. -/
theorem actual_clipped_payment (d m : ℕ) (z t a2 R : ℝ) (c : ℕ → ℝ)
    (A P : (ℕ → ℕ) → ℝ) (hz : 0 < z) (ht : 0 ≤ t) (hta : t ≤ a2)
    (hg : Guard d z a2 c)
    (hP : ∀ l, CapOK d m l → 0 ≤ P l)
    (hA : ∀ l, CapOK d m l → A l ≤ Real.exp (-R*t+t*loss d c l)) :
    jointExpect d m m 0 z (fun l => A l*min 2 (P l)) ≤
      Real.exp (-R*t)*jointExpect d m m 0 z P +
        2*budget d z a2 c*t*Real.exp (-(R-budget d z a2 c)*t) := by
  let E := Real.exp (-R*t)
  let B : (ℕ → ℕ) → ℝ := fun l => Real.exp (t*loss d c l)
  let K := budget d z a2 c
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hp : ∀ l, CapOK d m l →
      A l*min 2 (P l) ≤ E*P l+(2*E)*B l+(-2*E) := by
    intro l hl
    have hb : 1 ≤ B l := by
      dsimp [B]
      simpa only [Real.exp_zero] using
        Real.exp_le_exp.mpr (mul_nonneg ht (loss_nonneg d z a2 c hg l))
    have hu := hA l hl
    rw [Real.exp_add] at hu
    have hu' : A l ≤ E*B l := hu
    have hmin : 0 ≤ min 2 (P l) := le_min (by norm_num) (hP l hl)
    calc
      _ ≤ E*B l*min 2 (P l) := mul_le_mul_of_nonneg_right hu' hmin
      _ = E*min 2 (P l)+(E*(B l-1))*min 2 (P l) := by ring
      _ ≤ E*P l+(E*(B l-1))*2 := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hE)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hE (by linarith)))
      _ = _ := by ring
  have hh := joint_mono_cap d m m 0 le_rfl z hz.le _ _ hp
  rw [joint_linear d m m 0 le_rfl z hz.le P B E (2*E) (-2*E)] at hh
  have hm : jointExpect d m m 0 z B ≤ Real.exp (t*K) :=
    actual_exp_cap d m z t a2 c hz ht hta hg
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
      rw [show -(R-K)*t = -R*t+t*K by ring,Real.exp_add]
      dsimp [E]
      ring

end
#print axioms conditional_exp_cap
#print axioms joint_exp_cap
#print axioms actual_clipped_payment
end Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss.AngularMGF
