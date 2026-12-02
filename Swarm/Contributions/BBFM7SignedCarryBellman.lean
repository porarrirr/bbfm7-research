import Swarm.Contributions.BBFM7ActualMixtureError

/-! Signed Bellman payment under the literal finite carry law.
The parity correction turns the inherited lag into nonnegative innovations.
The relative second moment retains the signed saddle displacement rather than
applying a triangle inequality to each layer. No independent path law. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SignedCarryBellman
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

private lemma wmono (w f g : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i ∈ range n, f i ≤ g i) :
    weighted w f n ≤ weighted w g n := by
  unfold weighted
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i)

private lemma wnonneg (w f : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ weighted w f n := by
  unfold weighted
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

/-- Relative, not absolute, second moment. The test is the second
factorial moment; this preserves the negative linear term of a square. -/
theorem relative_second (w : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w (i+1) ≤ r*w i) :
    (1-r)*weighted w (fun i => (i:ℝ)^2) (n+1) ≤
      (1+r)*weighted w (fun i => (i:ℝ)) (n+1) := by
  let f : ℕ → ℝ := fun i => (i:ℝ)^2-(i:ℝ)
  have hf (i : ℕ) : 0 ≤ f i := by
    cases i with
    | zero => norm_num [f]
    | succ i =>
      dsimp [f]
      push_cast
      nlinarith only [sq_nonneg (i:ℝ), Nat.cast_nonneg (α := ℝ) i]
  have h := affine_test w f r n hr hw hf (by norm_num [f]) hs
  have he : (fun i : ℕ => f (i+1)) = (fun i : ℕ => f i+2*(i:ℝ)) := by
    funext i
    dsimp [f]
    push_cast
    ring
  rw [he, weighted_add, weighted_scale] at h
  have hF : weighted w f (n+1) =
      weighted w (fun i => (i:ℝ)^2) (n+1) -
      weighted w (fun i => (i:ℝ)) (n+1) :=
    weighted_sub w _ _ _
  rw [hF] at h
  nlinarith only [h]

def capMean (m : ℕ) (r : ℝ) : ℝ := min (m:ℝ) (r/(1-r))
def capRelative (m : ℕ) (r : ℝ) : ℝ := min (m:ℝ) ((1+r)/(1-r))

/-- For an innovation A*e+B*δ with arbitrary dependent parity δ∈[0,1],
the upper payment for its square plus any signed linear term is explicit.
In particular the sign of c is never replaced by its absolute value. -/
theorem signed_innovation (w : ℕ → ℝ) (r A B c : ℝ) (n m : ℕ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : n ≤ m) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w (i+1) ≤ r*w i)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1) :
    let f := fun i : ℕ => A*(i:ℝ)+B*δ i
    weighted w (fun i => (f i)^2+c*f i) (n+1) ≤
      (A*capMean m r+B)*max 0 (A*capRelative m r+2*B+c)*
        weighted w (fun _ => 1) (n+1) := by
  dsimp only
  let W := weighted w (fun _ => 1) (n+1)
  let E := weighted w (fun i => (i:ℝ)) (n+1)
  let Q := weighted w (fun i => (i:ℝ)^2) (n+1)
  let D := weighted w δ (n+1)
  let f : ℕ → ℝ := fun i => A*(i:ℝ)+B*δ i
  let U := A*capMean m r+B
  let V := A*capRelative m r+2*B
  have hW : 0 ≤ W := wnonneg _ _ _ hw (fun _ => by norm_num)
  have hE : 0 ≤ E := wnonneg _ _ _ hw (fun i => Nat.cast_nonneg i)
  have hD : 0 ≤ D := wnonneg _ _ _ hw (fun i => (hδ i).1)
  have hDW : D ≤ W := wmono _ _ _ _ hw (fun i _ => (hδ i).2)
  have he1' : E ≤ (r/(1-r))*W := by
    have h := first_moment_payment w r n hr hw hs
    change (1-r)*E ≤ r*W at h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sub_pos.mpr hr1)).2 (by linarith only [h])
  have he2 : Q ≤ ((1+r)/(1-r))*E := by
    have h := relative_second w r n hr hw hs
    change (1-r)*Q ≤ (1+r)*E at h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sub_pos.mpr hr1)).2 (by linarith only [h])
  have hcap1 : E ≤ (m:ℝ)*W := by
    rw [← weighted_const w (n+1) (m:ℝ)]
    apply wmono _ _ _ _ hw
    intro i hi
    exact_mod_cast (show i ≤ m by have := mem_range.mp hi; omega)
  have hcap2 : Q ≤ (m:ℝ)*E := by
    rw [← weighted_scale w (fun i => (i:ℝ)) (m:ℝ) (n+1)]
    apply wmono _ _ _ _ hw
    intro i hi
    have h : (i:ℝ) ≤ (m:ℝ) := by
      exact_mod_cast (show i ≤ m by have := mem_range.mp hi; omega)
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) i)]
  have h1 : E ≤ capMean m r*W := by
    unfold capMean
    by_cases h : (m:ℝ) ≤ r/(1-r)
    · rw [min_eq_left h]
      exact hcap1
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      exact he1'
  have h2 : Q ≤ capRelative m r*E := by
    unfold capRelative
    by_cases h : (m:ℝ) ≤ (1+r)/(1-r)
    · rw [min_eq_left h]
      exact hcap2
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      exact he2
  have hv : 0 ≤ capRelative m r := le_min (Nat.cast_nonneg _) (by positivity)
  have hf0 (i : ℕ) : 0 ≤ f i :=
    add_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) (mul_nonneg hB (hδ i).1)
  have hF : weighted w f (n+1) = A*E+B*D := by
    simp only [f, E, D, weighted_add, weighted_scale]
  have hF1 : weighted w f (n+1) ≤ U*W := by
    dsimp [U]
    nlinarith only [hF, mul_le_mul_of_nonneg_left h1 hA,
      mul_le_mul_of_nonneg_left hDW hB]
  have hF2 : weighted w (fun i => (f i)^2) (n+1) ≤
      A^2*Q+2*A*B*E+B^2*D := by
    calc
      _ ≤ weighted w (fun i => A^2*(i:ℝ)^2+2*A*B*(i:ℝ)+B^2*δ i) (n+1) := by
        apply wmono _ _ _ _ hw
        intro i _
        have hδ2 : (δ i)^2 ≤ δ i := by
          nlinarith only [mul_nonneg (hδ i).1 (sub_nonneg.mpr (hδ i).2)]
        have hlin := mul_le_mul_of_nonneg_left (hδ i).2
          (show 0 ≤ 2*A*B*(i:ℝ) by positivity)
        have hquad := mul_le_mul_of_nonneg_left hδ2 (sq_nonneg B)
        dsimp [f]
        nlinarith only [hlin,hquad]
      _ = _ := by simp only [weighted_add, weighted_scale, Q, E, D]
  have hFrel : weighted w (fun i => (f i)^2) (n+1) ≤ V*weighted w f (n+1) := by
    rw [hF]
    dsimp [V]
    have hq := mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
    have hx := mul_nonneg (add_nonneg (mul_nonneg hA hv) hB) (mul_nonneg hB hD)
    nlinarith only [hq,hx,hF2]
  change weighted w (fun i => (f i)^2+c*f i) (n+1) ≤ U*max 0 (V+c)*W
  rw [weighted_add, weighted_scale]
  calc
    _ ≤ (V+c)*weighted w f (n+1) := by nlinarith only [hFrel]
    _ ≤ max 0 (V+c)*weighted w f (n+1) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (wnonneg _ _ _ hw hf0)
    _ ≤ max 0 (V+c)*(U*W) :=
      mul_le_mul_of_nonneg_left hF1 (le_max_left _ _)
    _ = _ := by ring

/-- Telescoped carry coefficient. -/
def carryCoeff (d : ℕ) (z : ℝ) : ℝ :=
  2*(probability z-probability (levelTilt d z))

lemma carryCoeff_succ (d : ℕ) (z : ℝ) :
    carryCoeff (d+1) z =
      2*(probability z-probability (z^2))+carryCoeff d (z^2) := by
  simp only [carryCoeff, levelTilt]
  ring

lemma carryCoeff_nonneg (d : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ carryCoeff d z := by
  induction d generalizing z with
  | zero => simp [carryCoeff, levelTilt]
  | succ d ih =>
    rw [carryCoeff_succ]
    have hs : probability (z^2) ≤ probability z := by
      simpa only [probability, prob] using prob_square_le z hz hz1
    have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
    linarith only [hs, ih (z^2) (sq_pos_of_pos hz) hzz]

/-- Exact correction for the dyadic remainders of the initial row. -/
def correction : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | d+1, m, z => 2*correction d (m/2) (z^2)+carryCoeff d (z^2)*(m%2:ℕ)

def shiftedLoss (d m a : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  meanLoss d z l+correction d m z-carryCoeff d z*(m-a:ℕ)

def innovation (d m a : ℕ) (z : ℝ) (l : ℕ) : ℝ :=
  carryCoeff (d+1) z*(l-(m-a):ℕ)+carryCoeff d (z^2)*((m-l)%2:ℕ)

lemma meanLoss_cons (d : ℕ) (z : ℝ) (l : ℕ) (t : ℕ → ℕ) :
    meanLoss (d+1) z (consLag l t) =
      2*(probability z-probability (z^2))*(l:ℝ)+2*meanLoss d (z^2) t := by
  unfold meanLoss
  rw [Finset.sum_range_succ']
  simp only [consLag, levelTilt, pow_zero, mul_one]
  rw [Finset.mul_sum]
  have hsum :
      (∑ i ∈ range d, 2*(2:ℝ)^(i+1)*
        (probability (levelTilt i (z^2))-probability ((levelTilt i (z^2))^2))*(t i:ℝ)) =
      ∑ i ∈ range d, 2*(2*(2:ℝ)^i*
        (probability (levelTilt i (z^2))-probability ((levelTilt i (z^2))^2))*(t i:ℝ)) := by
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [hsum]
  ring

/-- Actual carry innovation identity; the two remainders must be retained. -/
theorem shiftedLoss_cons (d m a : ℕ) (z : ℝ) (l : ℕ) (t : ℕ → ℕ)
    (_ha : a ≤ m) (hl : l ≤ m) (hlo : m-a ≤ l) :
    shiftedLoss (d+1) m a z (consLag l t) =
      innovation d m a z l+2*shiftedLoss d (m/2) ((m-l)/2) (z^2) t := by
  have hnat : 2*(m/2-(m-l)/2)+(m%2) = l+(m-l)%2 := by omega
  have hreal : 2*((m/2-(m-l)/2:ℕ):ℝ)+(m%2:ℕ) = (l:ℝ)+((m-l)%2:ℕ) := by
    exact_mod_cast hnat
  simp only [shiftedLoss, innovation, meanLoss_cons, correction, carryCoeff_succ,
    Nat.cast_sub hlo]
  have h := congrArg (fun x : ℝ => carryCoeff d (z^2)*x) hreal
  nlinarith only [h]

def stepU (d m : ℕ) (z q : ℝ) : ℝ :=
  carryCoeff (d+1) z*capMean m (rho z*q)+carryCoeff d (z^2)
def stepV (d m : ℕ) (z q : ℝ) : ℝ :=
  carryCoeff (d+1) z*capRelative m (rho z*q)+2*carryCoeff d (z^2)

def meanCap : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | d+1, m, z => stepU d m z 1+2*meanCap d (m/2) (z^2)

def extra : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | d+1, m, z, q, S =>
    stepU d m z q*max 0 (stepV d m z q+4*meanCap d (m/2) (z^2)-2*S)+
      4*extra d (m/2) (z^2) 1 (S/2)

lemma stepU_nonneg (d m : ℕ) (z q : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hq : 0 ≤ q) (hr : rho z*q < 1) : 0 ≤ stepU d m z q := by
  have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
  have hcap : 0 ≤ capMean m (rho z*q) :=
    le_min (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (rho_nonneg z) hq) (by linarith))
  exact add_nonneg (mul_nonneg (carryCoeff_nonneg (d+1) z hz hz1) hcap)
    (carryCoeff_nonneg d (z^2) (sq_pos_of_pos hz) hzz)

/-- The one-sided Lipschitz bound is what permits the signed shift to
pass through the child conditional expectation. -/
theorem extra_shift (d m : ℕ) (z S h : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hh : 0 ≤ h) :
    extra d m z 1 (S-h) ≤ extra d m z 1 S+2*h*meanCap d m z := by
  induction d generalizing m z S h with
  | zero => simp [extra, meanCap]
  | succ d ih =>
    have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
    have hu := stepU_nonneg d m z 1 hz hz1 (by norm_num) (by simpa using rho_lt_one z hz)
    let C := stepV d m z 1+4*meanCap d (m/2) (z^2)
    have hm : max 0 (C-2*(S-h)) ≤ max 0 (C-2*S)+2*h := by
      apply max_le
      · linarith only [le_max_left 0 (C-2*S),hh]
      · linarith only [le_max_right 0 (C-2*S)]
    have ht := ih (m/2) (z^2) (S/2) (h/2) (sq_pos_of_pos hz) hzz (by positivity)
    rw [show S/2-h/2=(S-h)/2 by ring] at ht
    simp only [extra, meanCap]
    dsimp [C] at hm
    nlinarith only [mul_le_mul_of_nonneg_left hm hu,ht]

def rootMass (m a b : ℕ) (z q : ℝ) : ℝ :=
  weighted (fun i => q^i*excessWeight m a b z i) (fun _ => 1) (a-b+1) /
    weighted (excessWeight m a b z) (fun _ => 1) (a-b+1)

/-- One exact conditional step. The premise is the child statement at
strictly smaller depth; the following induction discharges it. -/
private theorem step (d m a b : ℕ) (z q S : ℝ)
    (ha : a ≤ m) (hz : 0 < z) (hz1 : z ≤ 1) (hq : 0 ≤ q)
    (hr : rho z*q < 1)
    (htail : ∀ a' : ℕ, a' ≤ m/2 → ∀ T : ℝ,
      jointExpect d (m/2) a' 0 (z^2)
        (fun t => (shiftedLoss d (m/2) a' (z^2) t-T)^2) ≤
        T^2+extra d (m/2) (z^2) 1 T) :
    jointExpect (d+1) m a b z
      (fun l => q^(l 0-(m-a))*(shiftedLoss (d+1) m a z l-S)^2) ≤
      rootMass m a b z q*(S^2+extra (d+1) m z q S) := by
  let w := excessWeight m a b z
  let v : ℕ → ℝ := fun i => q^i*w i
  let A := carryCoeff (d+1) z
  let B := carryCoeff d (z^2)
  let δ : ℕ → ℝ := fun i => ((m-(m-a+i))%2:ℕ)
  let f : ℕ → ℝ := fun i => A*(i:ℝ)+B*δ i
  let M := meanCap d (m/2) (z^2)
  let C := extra d (m/2) (z^2) 1 (S/2)
  have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
  have hA := carryCoeff_nonneg (d+1) z hz hz1
  have hB := carryCoeff_nonneg d (z^2) (sq_pos_of_pos hz) hzz
  have hδ (i : ℕ) : 0 ≤ δ i ∧ δ i ≤ 1 := by
    constructor
    · exact Nat.cast_nonneg _
    · dsimp [δ]
      exact_mod_cast (show (m-(m-a+i))%2 ≤ 1 by omega)
  have hw (i : ℕ) : 0 ≤ w i := excessWeight_nonneg m a b z hz.le i
  have hv (i : ℕ) : 0 ≤ v i := mul_nonneg (pow_nonneg hq _) (hw i)
  have hvs (i : ℕ) : v (i+1) ≤ (rho z*q)*v i := by
    calc
      _ ≤ q^(i+1)*(rho z*w i) :=
        mul_le_mul_of_nonneg_left (excessWeight_step m a b ha z hz i) (pow_nonneg hq _)
      _ = _ := by dsimp [v]; rw [pow_succ]; ring
  have hp := signed_innovation v (rho z*q) A B (4*M-2*S) (a-b) m
    (mul_nonneg (rho_nonneg z) hq) hr hA hB (by omega) hv hvs δ hδ
  change weighted v (fun i => (f i)^2+(4*M-2*S)*f i) (a-b+1) ≤
    stepU d m z q*max 0 (stepV d m z q+(4*M-2*S))*
      weighted v (fun _ => 1) (a-b+1) at hp
  have hpay :
      weighted v (fun i => (f i-S)^2+4*f i*M+4*C) (a-b+1) ≤
      weighted v (fun _ => 1) (a-b+1)*(S^2+extra (d+1) m z q S) := by
    have he : (fun i => (f i-S)^2+4*f i*M+4*C) =
        (fun i => (f i)^2+(4*M-2*S)*f i+(S^2+4*C)) := by
      funext i
      ring
    rw [he, weighted_add, weighted_const]
    simp only [extra]
    dsimp [M,C] at hp ⊢
    have hmax : stepV d m z q+(4*meanCap d (m/2) (z^2)-2*S) =
        stepV d m z q+4*meanCap d (m/2) (z^2)-2*S := by ring
    rw [hmax] at hp
    nlinarith only [hp]
  simp only [jointExpect, conditional, rootMass]
  have hW : 0 < weighted w (fun _ => 1) (a-b+1) := normalizer_pos m a b ha z hz.le
  apply (div_le_iff₀ hW).2
  calc
    _ ≤ weighted v (fun i => (f i-S)^2+4*f i*M+4*C) (a-b+1) := by
      unfold weighted
      apply sum_le_sum
      intro i hi
      let l := m-a+i
      have hl : l ≤ m := by dsimp [l]; have := mem_range.mp hi; omega
      have hlo : m-a ≤ l := by dsimp [l]; omega
      have hj : (m-l)/2 ≤ m/2 := by omega
      have hinc : innovation d m a z l=f i := by
        dsimp [innovation, f, A, B, δ, l]
        rw [show m-a+i-(m-a)=i by omega]
      have he :
          (fun t : ℕ → ℕ => q^((consLag l t) 0-(m-a))*
            (shiftedLoss (d+1) m a z (consLag l t)-S)^2) =
          (fun t : ℕ → ℕ => (q^i*4)*
            (shiftedLoss d (m/2) ((m-l)/2) (z^2) t-(S-f i)/2)^2) := by
        funext t
        rw [show (consLag l t) 0-(m-a)=i by simp [consLag,l],
          shiftedLoss_cons d m a z l t ha hl hlo,hinc]
        ring
      have hfun : 0 ≤ f i :=
        add_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) (mul_nonneg hB (hδ i).1)
      have ht := htail ((m-l)/2) hj ((S-f i)/2)
      have hL := extra_shift d (m/2) (z^2) (S/2) (f i/2)
        (sq_pos_of_pos hz) hzz (by positivity)
      rw [show S/2-f i/2=(S-f i)/2 by ring] at hL
      have hq4 : 0 ≤ q^i*4 := by positivity
      have hchild :
          jointExpect d (m/2) ((m-l)/2) 0 (z^2)
            (fun t => q^((consLag l t) 0-(m-a))*
              (shiftedLoss (d+1) m a z (consLag l t)-S)^2) ≤
            q^i*((f i-S)^2+4*f i*M+4*C) := by
        rw [he, joint_scale d (m/2) ((m-l)/2) 0 hj (z^2) (sq_nonneg z)]
        have h1 := mul_le_mul_of_nonneg_left ht hq4
        have h2 := mul_le_mul_of_nonneg_left hL hq4
        dsimp [M,C]
        nlinarith only [h1,h2]
      calc
        _ ≤ w i*(q^i*((f i-S)^2+4*f i*M+4*C)) :=
          mul_le_mul_of_nonneg_left hchild (hw i)
        _ = _ := by dsimp [v]; ring
    _ ≤ _ := hpay
    _ = _ := by
      change weighted v (fun _ => 1) (a-b+1)*(S^2+extra (d+1) m z q S) =
        (weighted v (fun _ => 1) (a-b+1)/weighted w (fun _ => 1) (a-b+1)*
          (S^2+extra (d+1) m z q S))*weighted w (fun _ => 1) (a-b+1)
      field_simp [ne_of_gt hW]

/-- The actual finite law satisfies the signed quadratic estimate at every
depth and every allowed starting capacity. No stochastic premise remains. -/
theorem actual_shifted_square (d m a b : ℕ) (z S : ℝ)
    (ha : a ≤ m) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m a b z (fun l => (shiftedLoss d m a z l-S)^2) ≤
      S^2+extra d m z 1 S := by
  induction d generalizing m a b z S with
  | zero => simp [jointExpect, shiftedLoss, meanLoss, correction, carryCoeff, levelTilt, extra]
  | succ d ih =>
    have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
    have h := step d m a b z 1 S ha hz hz1 (by norm_num)
      (by simpa using rho_lt_one z hz)
      (fun a' ha' T => ih (m/2) a' 0 (z^2) T ha' (sq_pos_of_pos hz) hzz)
    simpa [rootMass, one_pow, one_mul,
      ne_of_gt (normalizer_pos m a b ha z hz.le)] using h

/-- The root reweighting needed by the exact polar comparison is allowed.
The correction changes the center but not the actual loss variable. -/
theorem actual_root_weighted_square (d m : ℕ) (z q S : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hq : 0 ≤ q) (hr : rho z*q < 1) :
    jointExpect (d+1) m m 0 z
      (fun l => q^(l 0)*(meanLoss (d+1) z l-S)^2) ≤
      rootMass m m 0 z q*((S+correction (d+1) m z)^2+
        extra (d+1) m z q (S+correction (d+1) m z)) := by
  have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
  have h := step d m m 0 z q (S+correction (d+1) m z)
    le_rfl hz hz1 hq hr (fun a' ha' T =>
      actual_shifted_square d (m/2) a' 0 (z^2) T ha' (sq_pos_of_pos hz) hzz)
  have he : (fun l : ℕ → ℕ => q^(l 0-(m-m))*
      (shiftedLoss (d+1) m m z l-(S+correction (d+1) m z))^2) =
      (fun l : ℕ → ℕ => q^(l 0)*(meanLoss (d+1) z l-S)^2) := by
    funext l
    simp only [Nat.sub_self, Nat.sub_zero, shiftedLoss, Nat.cast_zero, mul_zero, sub_zero]
    ring
  rw [he] at h
  exact h

/-- Analytic normalizing mass bound, from the source-linked root MGF. -/
theorem rootMass_le (m a b : ℕ) (z q : ℝ) (ha : a ≤ m)
    (hz : 0 < z) (hq : 1 ≤ q) (hr : rho z*q < 1) :
    rootMass m a b z q ≤ (1-rho z)/(1-rho z*q) := by
  have h := actual_excess_mgf m a b ha z q hz hq
  have hw : 0 < weighted (excessWeight m a b z) (fun _ => 1) (a-b+1) :=
    normalizer_pos m a b ha z hz.le
  have he : weighted (fun i => q^i*excessWeight m a b z i) (fun _ => 1) (a-b+1) =
      weighted (excessWeight m a b z) (fun i => q^i) (a-b+1) := by
    unfold weighted
    apply sum_congr rfl
    intro i _
    ring
  unfold rootMass
  rw [he]
  apply (div_le_div_iff₀ hw (sub_pos.mpr hr)).2
  nlinarith only [h]

end
end Swarm.BBFM7.SignedCarryBellman

#print axioms Swarm.BBFM7.SignedCarryBellman.actual_root_weighted_square
