import Swarm.Contributions.BBFM7OuterDependentMoments

set_option exponentiation.threshold 1024

/-! Literal coarse-tail moment transport.
The same capacity bound controls every dyadic layer.  Retaining the
telescoping differences of squared probabilities pays the entire
coarse square, including cross terms, with first moments alone. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.CoarseLossTelescoping

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open SourcePathKernel.AllTiltDisplacement
open RetainedFourier RetainedFourier.GoodPath

noncomputable section
set_option maxHeartbeats 2000000

def loss (p y : ℕ → ℝ) (h t : ℕ) : ℝ :=
  ∑ j ∈ range t, 2 * (p (h+j) - p (h+j+1)) * y (h+j)

def ledger (p y : ℕ → ℝ) (h t : ℕ) : ℝ :=
  ∑ j ∈ range t, (p (h+j)^2 - p (h+j+1)^2) * y (h+j)

private lemma shifted_head (f : ℕ → ℝ) (h t : ℕ) :
    (∑ j ∈ range (t+1), f (h+j)) =
      f h + ∑ j ∈ range t, f (h+1+j) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero]
  have he : (∑ j ∈ range t, f (h+(j+1))) =
      ∑ j ∈ range t, f (h+1+j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show h+(j+1)=h+1+j by omega]
  rw [he]
  ring

private lemma loss_head (p y : ℕ → ℝ) (h t : ℕ) :
    loss p y h (t+1) = 2*(p h-p (h+1))*y h + loss p y (h+1) t := by
  exact shifted_head (fun i => 2*(p i-p (i+1))*y i) h t

private lemma ledger_head (p y : ℕ → ℝ) (h t : ℕ) :
    ledger p y h (t+1) = (p h^2-p (h+1)^2)*y h + ledger p y (h+1) t := by
  exact shifted_head (fun i => (p i^2-p (i+1)^2)*y i) h t

/-- A pathwise square inequality, not Minkowski and not independence.
No bound on the number of terms is needed. -/
theorem capacity_square_ledger (p y : ℕ → ℝ) (M : ℝ) (h t : ℕ)
    (hM : 0 ≤ M) (hp : ∀ i, 0 ≤ p i)
    (hdec : ∀ i, p (i+1) ≤ p i)
    (hy : ∀ i, h ≤ i → i < h+t → 0 ≤ y i ∧ y i ≤ M) :
    0 ≤ loss p y h t ∧
      loss p y h t ≤ 2*M*p h ∧
      (loss p y h t)^2 ≤ 4*M*ledger p y h t := by
  induction t generalizing h with
  | zero =>
    simp only [loss, ledger, range_zero, sum_empty, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact ⟨le_rfl, mul_nonneg (mul_nonneg (by norm_num) hM) (hp h), le_rfl⟩
  | succ t ih =>
    obtain ⟨ht0, htcap, htsq⟩ := ih (h+1) (fun i hi1 hi2 => hy i (by omega) (by omega))
    obtain ⟨hy0, hyM⟩ := hy h le_rfl (by omega)
    let a := p h - p (h+1)
    let b := y h
    let T := loss p y (h+1) t
    have ha : 0 ≤ a := sub_nonneg.mpr (hdec h)
    have hb : 0 ≤ b := hy0
    have hbM : b ≤ M := hyM
    have hT : 0 ≤ T := ht0
    have hTcap : T ≤ 2*M*p (h+1) := htcap
    have hT2 : T^2 ≤ 4*M*ledger p y (h+1) t := htsq
    rw [loss_head, ledger_head]
    change 0 ≤ 2*a*b+T ∧ 2*a*b+T ≤ 2*M*p h ∧
      (2*a*b+T)^2 ≤ 4*M*((p h^2-p (h+1)^2)*b+ledger p y (h+1) t)
    refine ⟨add_nonneg (by positivity) hT, ?_, ?_⟩
    · calc
        2*a*b+T ≤ 2*a*M+2*M*p (h+1) :=
          add_le_add (mul_le_mul_of_nonneg_left hbM (by positivity)) hTcap
        _ = 2*M*p h := by dsimp [a]; ring
    · have hb2 : b*b ≤ M*b := mul_le_mul_of_nonneg_right hbM hb
      have hfirst : (2*a*b)^2 ≤ 4*M*a^2*b := by
        calc
          _ = (4*a^2)*(b*b) := by ring
          _ ≤ (4*a^2)*(M*b) := mul_le_mul_of_nonneg_left hb2 (by positivity)
          _ = _ := by ring
      have hcross : 2*(2*a*b)*T ≤ 8*M*a*b*p (h+1) := by
        calc
          _ ≤ 2*(2*a*b)*(2*M*p (h+1)) :=
            mul_le_mul_of_nonneg_left hTcap (by positivity)
          _ = _ := by ring
      calc
        (2*a*b+T)^2 = (2*a*b)^2+2*(2*a*b)*T+T^2 := by ring
        _ ≤ 4*M*a^2*b+8*M*a*b*p (h+1)+4*M*ledger p y (h+1) t :=
          add_le_add (add_le_add hfirst hcross) hT2
        _ = _ := by dsimp [a]; ring

def pAt (z : ℝ) (i : ℕ) : ℝ := SmallTilt.prob (levelTilt i z)

def scaledLag (l : ℕ → ℕ) (i : ℕ) : ℝ := (2:ℝ)^i * (l i:ℝ)

def coarseLoss (h t : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  loss (pAt z) (scaledLag l) h t

def coarseBudget (h t : ℕ) (z : ℝ) : ℝ :=
  6 * ∑ j ∈ range t, (2:ℝ)^(h+j)*pAt z (h+j)

lemma pAt_nonneg (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (i : ℕ) :
    0 ≤ pAt z i :=
  SmallTilt.prob_nonneg _ (levelTilt_range i z hz hz1).1.le

lemma pAt_step (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (i : ℕ) :
    pAt z (i+1) ≤ pAt z i := by
  unfold pAt
  rw [levelTilt_step]
  exact prob_child_le _ (levelTilt_range i z hz hz1).1 (levelTilt_range i z hz hz1).2

lemma scaledLag_cap (d m i : ℕ) (l : ℕ → ℕ) (hc : CapOK d m l) (hi : i < d) :
    0 ≤ scaledLag l i ∧ scaledLag l i ≤ (m:ℝ) := by
  constructor
  · unfold scaledLag
    positivity
  · have hn : l i * 2^i ≤ m :=
      (Nat.mul_le_mul_right (2^i) (hc i hi)).trans (Nat.div_mul_le_self m (2^i))
    have hr : (l i:ℝ)*(2:ℝ)^i ≤ (m:ℝ) := by exact_mod_cast hn
    simpa only [scaledLag, mul_comm] using hr

theorem actual_path_coarse (m h t : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hc : CapOK (h+t) m l) :
    0 ≤ coarseLoss h t z l ∧
      coarseLoss h t z l ≤ 2*(m:ℝ)*pAt z h ∧
      (coarseLoss h t z l)^2 ≤ 4*(m:ℝ)*ledger (pAt z) (scaledLag l) h t :=
  capacity_square_ledger _ _ _ _ _ (by positivity)
    (pAt_nonneg z hz hz1) (pAt_step z hz hz1)
    (fun i _ hi => scaledLag_cap (h+t) m i l hc hi)

theorem meanLoss_split (h t : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss (h+t) z l = meanLoss h z l + coarseLoss h t z l := by
  unfold meanLoss coarseLoss loss
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold pAt scaledLag
  rw [levelTilt_step]
  change 2*(2:ℝ)^(h+j)*(probability (levelTilt (h+j) z)-
    probability ((levelTilt (h+j) z)^2))*(l (h+j):ℝ) =
    2*(probability (levelTilt (h+j) z)-probability ((levelTilt (h+j) z)^2))*
      ((2:ℝ)^(h+j)*(l (h+j):ℝ))
  ring

lemma coarseBudget_nonneg (h t : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ coarseBudget h t z := by
  unfold coarseBudget
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (pAt_nonneg z hz hz1 (h+j)))

/-- Actual joint law: the coarse second moment is controlled entirely
by the proved first scaled-lag moment, for arbitrary m and depth. -/
theorem actual_coarse_square (m h t : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect (h+t) m m 0 z (fun l => (coarseLoss h t z l)^2) ≤
      (m:ℝ)*coarseBudget h t z := by
  let d := h+t
  let f := fun j l => (pAt z (h+j)^2-pAt z (h+j+1)^2)*scaledLag l (h+j)
  have hpt := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => (coarseLoss h t z l)^2)
    (fun l => 4*(m:ℝ)*∑ j ∈ range t, f j l)
    (fun l hl => (actual_path_coarse m h t z l hz hz1 hl).2.2)
  have heq : jointExpect d m m 0 z (fun l => 4*(m:ℝ)*∑ j ∈ range t, f j l) =
      4*(m:ℝ)*∑ j ∈ range t, jointExpect d m m 0 z (f j) := by
    rw [joint_scale d m m 0 le_rfl z hz.le, joint_sum d m m 0 le_rfl z hz.le]
  rw [heq] at hpt
  have hmarg : ∀ j ∈ range t, jointExpect d m m 0 z (f j) ≤
      (3/2)*((2:ℝ)^(h+j)*pAt z (h+j)) := by
    intro j hj
    let i := h+j
    let P := pAt z i
    let w := (2:ℝ)^i
    have hP : 0 ≤ P := pAt_nonneg z hz hz1 i
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hi : i < d := by dsimp [i,d]; have := mem_range.mp hj; omega
    have hmono := joint_mono_cap d m m 0 le_rfl z hz.le (f j)
      (fun l => (w*P)*(P*(l i:ℝ))) (by
        intro l _
        change (P^2-pAt z (i+1)^2)*(w*(l i:ℝ)) ≤ (w*P)*(P*(l i:ℝ))
        calc
          _ ≤ P^2*(w*(l i:ℝ)) :=
            mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
          _ = _ := by ring)
    have hupper : jointExpect d m m 0 z (fun l => (w*P)*(P*(l i:ℝ))) =
        (w*P)*pathExpect i m m 0 z (fun n => P*(n:ℝ)) := by
      rw [joint_scale d m m 0 le_rfl z hz.le (w*P) (fun l => P*(l i:ℝ)),
        joint_marginal d i m m 0 hi le_rfl z hz.le (fun n => P*(n:ℝ))]
    rw [hupper] at hmono
    have hm := (actual_scaled_lag_moments i m 0 z hz hz1).1
    change pathExpect i m m 0 z (fun n => P*(n:ℝ)) ≤ 3/2 at hm
    calc
      _ ≤ (w*P)*pathExpect i m m 0 z (fun n => P*(n:ℝ)) := hmono
      _ ≤ (w*P)*(3/2) := mul_le_mul_of_nonneg_left hm (mul_nonneg hw hP)
      _ = _ := by dsimp [w,P,i]; ring
  have hs := Finset.sum_le_sum hmarg
  calc
    _ ≤ 4*(m:ℝ)*∑ j ∈ range t, jointExpect d m m 0 z (f j) := hpt
    _ ≤ 4*(m:ℝ)*∑ j ∈ range t, (3/2)*((2:ℝ)^(h+j)*pAt z (h+j)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by unfold coarseBudget; rw [← Finset.mul_sum]; ring

/-- No coarse/fine independence or unproved covariance assumption.
The signed fine positive part, already used in the Taylor ledger,
is sufficient to pay the full centered square. -/
theorem actual_full_square (m h t : ℕ) (z S : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect (h+t) m m 0 z (fun l => (meanLoss (h+t) z l-S)^2) ≤
      jointExpect (h+t) m m 0 z (fun l => (meanLoss h z l-S)^2) +
      (4*(m:ℝ)*pAt z h) *
        jointExpect (h+t) m m 0 z (fun l => max 0 (meanLoss h z l-S)) +
      (m:ℝ)*coarseBudget h t z := by
  let d := h+t
  let F := fun l => meanLoss h z l-S
  let T := coarseLoss h t z
  let C := 4*(m:ℝ)*pAt z h
  have hmain := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => (meanLoss d z l-S)^2)
    (fun l => F l^2+C*max 0 (F l)+(T l)^2) (by
      intro l hl
      obtain ⟨ht0, htcap, _⟩ := actual_path_coarse m h t z l hz hz1 hl
      have hT : 0 ≤ T l := ht0
      have hC : 2*T l ≤ C := by dsimp [T,C]; linarith only [htcap]
      have hcross : 2*(F l)*(T l) ≤ C*max 0 (F l) := by
        calc
          _ = (2*T l)*F l := by ring
          _ ≤ (2*T l)*max 0 (F l) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right hC (le_max_left _ _)
      have he := meanLoss_split h t z l
      change (meanLoss (h+t) z l-S)^2 ≤ _
      rw [he]
      change (meanLoss h z l+T l-S)^2 ≤ _
      calc
        _ = (F l)^2+2*(F l)*(T l)+(T l)^2 := by dsimp [F]; ring
        _ ≤ _ := by linarith [hcross])
  rw [joint_add d m m 0 le_rfl z hz.le (fun l => F l^2+C*max 0 (F l)) (fun l => (T l)^2),
    joint_add d m m 0 le_rfl z hz.le (fun l => F l^2) (fun l => C*max 0 (F l)),
    joint_scale d m m 0 le_rfl z hz.le C (fun l => max 0 (F l))] at hmain
  nlinarith only [hmain, (actual_coarse_square m h t z hz hz1)]

/-- The positive-part moment transport for the literal full loss. -/
theorem actual_full_positive (m h t : ℕ) (z S : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect (h+t) m m 0 z (fun l => max 0 (meanLoss (h+t) z l-S)) ≤
      jointExpect (h+t) m m 0 z (fun l => max 0 (meanLoss h z l-S)) +
      Real.sqrt ((m:ℝ)*coarseBudget h t z) := by
  let d := h+t
  let B := (m:ℝ)*coarseBudget h t z
  let T := coarseLoss h t z
  have hB : 0 ≤ B := mul_nonneg (by positivity) (coarseBudget_nonneg h t z hz hz1)
  have ht2 : jointExpect d m m 0 z (fun l => (T l)^2) ≤ (Real.sqrt B)^2 := by
    rw [Real.sq_sqrt hB]
    exact actual_coarse_square m h t z hz hz1
  have ht1 := joint_abs_mean_le d m z hz.le T (Real.sqrt B) (Real.sqrt_nonneg _) ht2
  have hmain := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => max 0 (meanLoss d z l-S))
    (fun l => max 0 (meanLoss h z l-S)+|T l|) (by
      intro l _
      change max 0 (meanLoss (h+t) z l-S) ≤ _
      rw [meanLoss_split]
      apply max_le
      · exact add_nonneg (le_max_left _ _) (abs_nonneg _)
      · have hx := le_max_right (0:ℝ) (meanLoss h z l-S)
        have hy := le_abs_self (T l)
        change meanLoss h z l+T l-S ≤ _
        linarith only [hx,hy])
  rw [joint_add d m m 0 le_rfl z hz.le (fun l => max 0 (meanLoss h z l-S))
    (fun l => |T l|)] at hmain
  nlinarith only [hmain, ht1]

/-- A finite geometric potential bounds the infinite-depth remainder.
The proof is an induction on the actual number of remaining layers. -/
lemma tail_potential (h t : ℕ) (z R : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (_hR : 0 ≤ R) (hR2 : 2*R ≤ 1) (hr : levelTilt h z ≤ R) :
    (1-2*R)*(∑ j ∈ range t, (2:ℝ)^(h+j)*pAt z (h+j)) ≤
      (2:ℝ)^h*levelTilt h z := by
  induction t generalizing h with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero]
    exact mul_nonneg (by positivity) (levelTilt_range h z hz hz1).1.le
  | succ t ih =>
    let r := levelTilt h z
    let w := (2:ℝ)^h
    have hr0 : 0 ≤ r := (levelTilt_range h z hz hz1).1.le
    have hr1 : r ≤ 1 := (levelTilt_range h z hz hz1).2
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hr2 : r^2 ≤ r := by nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
    have hrnext : levelTilt (h+1) z ≤ R := by
      rw [levelTilt_step]
      exact hr2.trans hr
    have ht := ih (h+1) hrnext
    have hp : pAt z h ≤ r := prob_le_tilt _ hr0
    have hc : 0 ≤ 1-2*R := by linarith only [hR2]
    have hn : (2:ℝ)^(h+1)*levelTilt (h+1) z ≤ 2*R*(w*r) := by
      rw [pow_succ,levelTilt_step]
      have hsq : r*r ≤ R*r := mul_le_mul_of_nonneg_right hr hr0
      calc
        _ = (2*w)*(r*r) := by dsimp [r,w]; ring
        _ ≤ (2*w)*(R*r) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by ring
    rw [shifted_head (fun i => (2:ℝ)^i*pAt z i)]
    change (1-2*R)*(w*pAt z h+∑ j ∈ range t, (2:ℝ)^(h+1+j)*pAt z (h+1+j)) ≤ w*r
    calc
      _ = (1-2*R)*(w*pAt z h)+(1-2*R)*(∑ j ∈ range t, (2:ℝ)^(h+1+j)*pAt z (h+1+j)) := by ring
      _ ≤ (1-2*R)*(w*r)+2*R*(w*r) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hw) hc) (ht.trans hn)
      _ = _ := by ring

theorem coarseBudget_bound (h t : ℕ) (z R : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hR : 0 ≤ R) (hR2 : 2*R < 1) (hr : levelTilt h z ≤ R) :
    coarseBudget h t z ≤ 6*(2:ℝ)^h*R/(1-2*R) := by
  have hden : 0 < 1-2*R := by linarith
  have ht := tail_potential h t z R hz hz1 hR hR2.le hr
  have hn : (2:ℝ)^h*levelTilt h z ≤ (2:ℝ)^h*R :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  apply (le_div_iff₀ hden).2
  unfold coarseBudget
  calc
    _ = 6*((1-2*R)*(∑ j ∈ range t, (2:ℝ)^(h+j)*pAt z (h+j))) := by ring
    _ ≤ 6*((2:ℝ)^h*R) := mul_le_mul_of_nonneg_left (ht.trans hn) (by norm_num)
    _ = _ := by ring

/-- The original moderate grid omits all strides at least 512.
Its 10^-9 L2 padding is valid for every depth and every row. -/
theorem moderate_remainder_square (m t : ℕ) (z : ℝ)
    (hz : 0 < z) (hz9 : z ≤ 8/9) :
    jointExpect (9+t) m m 0 z (fun l => (coarseLoss 9 t z l)^2) ≤
      (m:ℝ)*(1/10^18) := by
  have hz1 : z ≤ 1 := by linarith
  let R : ℝ := (8/9)^512
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR2 : 2*R < 1 := by norm_num [R]
  have hr : levelTilt 9 z ≤ R := by
    rw [levelTilt_pow]
    change z^512 ≤ R
    exact pow_le_pow_left₀ hz.le hz9 _
  have hnum : 6*(2:ℝ)^9*R/(1-2*R) ≤ 1/10^18 := by norm_num [R]
  exact (actual_coarse_square m 9 t z hz hz1).trans
    (mul_le_mul_of_nonneg_left
      ((coarseBudget_bound 9 t z R hz hz1 hR hR2 hr).trans hnum) (by positivity))

end
end Swarm.BBFM7.CoarseLossTelescoping
