import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Finite stop-loss tests for the actual polar root distribution.
The signed hinge, rather than the absolute centered L2 norm, pays
both the mixed phase term and the mixed root/tail square term. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.PolarStopLoss

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits

noncomputable section
set_option maxHeartbeats 2000000

def g1 (r : ℝ) : ℝ := r/(1-r)
def g2 (r : ℝ) : ℝ := r*(1+r)/(1-r)^2

def hinge (a : ℝ) (i : ℕ) : ℝ := max 0 (a*(i:ℝ)-1)

def centeredCap (a r : ℝ) : ℝ :=
  1+max 0 (a*(1+r)/(1-r)-2)*a*g1 r

def hingeFirstCap (a r : ℝ) : ℝ :=
  Real.exp (-(1-a)/(a/(1-r)))*a*g1 r

def hingeSecondCap (a r : ℝ) : ℝ :=
  Real.exp (-(1-a)/(a/(1-r)))*a^2*g2 r

lemma wmono (w f g : ℕ → ℝ) (n : ℕ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, f i ≤ g i) : weighted w f n ≤ weighted w g n := by
  unfold weighted
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

lemma wnonneg (w f : ℕ → ℝ) (n : ℕ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ weighted w f n := by
  unfold weighted
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hf i))

lemma step_power (w : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ i, w (i+1) ≤ r*w i) (h i : ℕ) :
    w (i+h) ≤ r^h*w i := by
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      _ ≤ r*w (i+h) := by simpa [Nat.add_assoc] using hs (i+h)
      _ ≤ r*(r^h*w i) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ]; ring

lemma raw_moments (w : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w (i+1) ≤ r*w i) :
    weighted w (fun i => (i:ℝ)) (n+1) ≤ g1 r*weighted w (fun _ => 1) (n+1) ∧
    weighted w (fun i => (i:ℝ)^2) (n+1) ≤ g2 r*weighted w (fun _ => 1) (n+1) ∧
    (1-r)*weighted w (fun i => (i:ℝ)^2) (n+1) ≤
      (1+r)*weighted w (fun i => (i:ℝ)) (n+1) := by
  have hd : 0 < 1-r := by linarith
  have h1 := first_moment_payment w r n hr hw hs
  have h2 := second_moment_payment w r n hr hr1.le hw hs
  have h := affine_test w (fun i => (i:ℝ)*((i:ℝ)-1)) r n hr hw
    (fun i => by
      cases i with
      | zero => norm_num
      | succ i =>
        rw [Nat.cast_succ]
        have hi : ((i:ℝ)+1)-1=(i:ℝ) := by ring
        rw [hi]
        positivity)
    (by norm_num) hs
  have he : (fun i : ℕ => ((i:ℝ)+1)*((i:ℝ)+1-1)) =
      (fun i : ℕ => (i:ℝ)^2+(i:ℝ)) := by funext i; ring
  have hf : (fun i : ℕ => (i:ℝ)*((i:ℝ)-1)) =
      (fun i : ℕ => (i:ℝ)^2-(i:ℝ)) := by funext i; ring
  simp only [Nat.cast_succ] at h
  rw [he,hf,weighted_add,weighted_sub] at h
  refine ⟨?_,?_,by nlinarith only [h]⟩
  · apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ r*weighted w (fun _ => 1) (n+1) := h1
      _ = _ := by unfold g1; field_simp [hd.ne']
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    calc
      _ ≤ r*(1+r)*weighted w (fun _ => 1) (n+1) := h2
      _ = _ := by unfold g2; field_simp [hd.ne']

/-- The relative second moment preserves cancellation at the root. -/
theorem centered_square (w : ℕ → ℝ) (n : ℕ) (a r : ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hr1 : r < 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, w (i+1) ≤ r*w i) :
    weighted w (fun i => (a*(i:ℝ)-1)^2) (n+1) ≤
      centeredCap a r * weighted w (fun _ => 1) (n+1) := by
  let S := weighted w (fun _ => 1) (n+1)
  let U := weighted w (fun i => (i:ℝ)) (n+1)
  let V := weighted w (fun i => (i:ℝ)^2) (n+1)
  let c := a*(1+r)/(1-r)-2
  have hd : 0 < 1-r := by linarith
  have h := raw_moments w n r hr hr1 hw hs
  have hU : 0 ≤ U := wnonneg w _ _ hw (fun i => by positivity)
  have hV : V ≤ (1+r)/(1-r)*U := by
    apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ (1+r)*U := h.2.2
      _ = _ := by field_simp [hd.ne']
  have hh := mul_le_mul_of_nonneg_left hV (sq_nonneg a)
  have hmax := mul_le_mul_of_nonneg_right (le_max_right 0 c) (mul_nonneg ha hU)
  have hU' : max 0 c*a*U ≤ max 0 c*a*(g1 r*S) :=
    mul_le_mul_of_nonneg_left h.1 (mul_nonneg (le_max_left 0 c) ha)
  have he : (fun i : ℕ => (a*(i:ℝ)-1)^2) =
      (fun i : ℕ => a^2*(i:ℝ)^2 + (-2*a)*(i:ℝ)+1) := by funext i; ring
  rw [he,weighted_add,weighted_add,weighted_scale,weighted_scale]
  change a^2*V+(-2*a)*U+S ≤ (1+max 0 c*a*g1 r)*S
  dsimp [c] at hmax hU' ⊢
  have hkey : a^2*((1+r)/(1-r)*U)-2*a*U =
      (a*(1+r)/(1-r)-2)*(a*U) := by ring
  nlinarith only [hh,hmax,hU',hkey]

/-- Finite shift: no infinite geometric law or monotonicity of the
centered square is assumed. -/
theorem hinge_shift (w : ℕ → ℝ) (n h : ℕ) (a r : ℝ)
    (ha : 0 ≤ a) (hh : a*(h:ℝ) ≤ 1)
    (hr : 0 ≤ r) (hr1 : r < 1) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, n+1 ≤ i → w i=0)
    (hs : ∀ i, w (i+1) ≤ r*w i) :
    weighted w (hinge a) (n+1) ≤ r^h*a*g1 r*weighted w (fun _ => 1) (n+1) ∧
    weighted w (fun i => (hinge a i)^2) (n+1) ≤
      r^h*a^2*g2 r*weighted w (fun _ => 1) (n+1) := by
  have hp (i : ℕ) : hinge a i ≤ a*shifted h (fun j => (j:ℝ)) i := by
    unfold hinge shifted
    by_cases hi : h ≤ i
    · simp only [hi,ite_true,Nat.cast_sub hi]
      apply max_le
      · exact mul_nonneg ha (sub_nonneg.mpr (by exact_mod_cast hi))
      · nlinarith only [hh]
    · simp only [hi,ite_false,mul_zero]
      apply max_le le_rfl
      have hle : (i:ℝ) ≤ (h:ℝ) := by exact_mod_cast (by omega : i ≤ h)
      linarith only [mul_le_mul_of_nonneg_left hle ha,hh]
  have hsq (i : ℕ) : (hinge a i)^2 ≤
      a^2*shifted h (fun j => (j:ℝ)^2) i := by
    have hb := pow_le_pow_left₀ (le_max_left 0 (a*(i:ℝ)-1)) (hp i) 2
    have hid : (a*shifted h (fun j => (j:ℝ)) i)^2 =
        a^2*shifted h (fun j => (j:ℝ)^2) i := by
      unfold shifted
      by_cases hi : h ≤ i <;> simp [hi,mul_pow]
    rw [← hid]
    exact hb
  have hstep := step_power w r hr hs h
  constructor
  · calc
      _ ≤ weighted w (fun i => a*shifted h (fun j => (j:ℝ)) i) (n+1) :=
        wmono w _ _ _ hw hp
      _ = a*weighted (fun i => w (i+h)) (fun j => (j:ℝ)) (n+1) := by
        rw [weighted_scale,shift_test w (n+1) hz]
      _ ≤ a*(r^h*weighted w (fun j => (j:ℝ)) (n+1)) :=
        mul_le_mul_of_nonneg_left (shift_le w _ (n+1) h (r^h)
          (fun i => by positivity) hstep) ha
      _ ≤ a*(r^h*(g1 r*weighted w (fun _ => 1) (n+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (raw_moments w n r hr hr1 hw hs).1 (pow_nonneg hr h)) ha
      _ = _ := by ring
  · calc
      _ ≤ weighted w (fun i => a^2*shifted h (fun j => (j:ℝ)^2) i) (n+1) :=
        wmono w _ _ _ hw hsq
      _ = a^2*weighted (fun i => w (i+h)) (fun j => (j:ℝ)^2) (n+1) := by
        rw [weighted_scale,shift_test w (n+1) hz]
      _ ≤ a^2*(r^h*weighted w (fun j => (j:ℝ)^2) (n+1)) :=
        mul_le_mul_of_nonneg_left (shift_le w _ (n+1) h (r^h)
          (fun i => sq_nonneg _) hstep) (sq_nonneg a)
      _ ≤ a^2*(r^h*(g2 r*weighted w (fun _ => 1) (n+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (raw_moments w n r hr hr1 hw hs).2.1 (pow_nonneg hr h)) (sq_nonneg a)
      _ = _ := by ring

/-- Continuous exponential enclosure, using the exact floor only in the
proof. The resulting scalar has no integer cutoff parameter. -/
theorem hinge_caps (w : ℕ → ℝ) (n : ℕ) (a r : ℝ)
    (ha : 0 < a) (_ha1 : a ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, n+1 ≤ i → w i=0)
    (hs : ∀ i, w (i+1) ≤ r*w i) :
    weighted w (hinge a) (n+1) ≤ hingeFirstCap a r*weighted w (fun _ => 1) (n+1) ∧
    weighted w (fun i => (hinge a i)^2) (n+1) ≤
      hingeSecondCap a r*weighted w (fun _ => 1) (n+1) := by
  let h := ⌊1/a⌋₊
  have hfloor : (h:ℝ) ≤ 1/a := Nat.floor_le (by positivity)
  have hnext : 1/a < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : a*(h:ℝ) ≤ 1 := by
    have h' := (le_div_iff₀ ha).1 hfloor
    linarith only [h']
  have hh' : (1-a)/a ≤ (h:ℝ) := by
    have he : (1-a)/a = 1/a-1 := by field_simp [ha.ne']
    rw [he]
    linarith only [hnext]
  have hd : 0 < 1-r := by linarith
  have hexp : r^h ≤ Real.exp (-(1-a)/(a/(1-r))) := by
    have hbase : r ≤ Real.exp (r-1) := by
      linarith only [Real.add_one_le_exp (r-1)]
    calc
      _ ≤ Real.exp (r-1)^h := pow_le_pow_left₀ hr hbase h
      _ = Real.exp ((r-1)*(h:ℝ)) := (exp_nat_mul (r-1) h).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have he : -(1-a)/(a/(1-r)) = -(1-r)*((1-a)/a) := by
          field_simp [ha.ne',hd.ne']
        rw [he]
        nlinarith only [mul_le_mul_of_nonneg_left hh' hd.le]
  have hbound := hinge_shift w n h a r ha.le hh hr hr1 hw hz hs
  have hS := wnonneg w (fun _ => 1) (n+1) hw (fun _ => by norm_num)
  have h1 : 0 ≤ a*g1 r*weighted w (fun _ => 1) (n+1) := by
    exact mul_nonneg (mul_nonneg ha.le (div_nonneg hr hd.le)) hS
  have h2 : 0 ≤ a^2*g2 r*weighted w (fun _ => 1) (n+1) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg a)
      (div_nonneg (mul_nonneg hr (by linarith)) (sq_nonneg _))) hS
  constructor
  · have he := mul_le_mul_of_nonneg_right hexp h1
    unfold hingeFirstCap
    nlinarith only [hbound.1,he]
  · have he := mul_le_mul_of_nonneg_right hexp h2
    unfold hingeSecondCap
    nlinarith only [hbound.2,he]

end
end Swarm.BBFM7.PolarStopLoss
