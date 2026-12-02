import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Actual dependent marginal payments for the existing four-band moderate
ledger. The sharper normalized cap uses the FIRST scaled moment and the
literal finite support, not a comparison of variances or two independent
laws. The depth-nine remainder is uniform even when m is unbounded. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateNormalizedSuffix

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section
set_option maxHeartbeats 2000000

def weight (z : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*(probability (levelTilt i z)-probability ((levelTilt i z)^2))

def weightedLag (W : ℝ) (i : ℕ) (l : ℕ → ℕ) : ℝ := W*(l i:ℝ)
def scaledLag (z : ℝ) (i : ℕ) (l : ℕ → ℕ) : ℝ :=
  SmallTilt.prob (levelTilt i z)*(l i:ℝ)

lemma weight_bounds (i : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ weight z i ∧ weight z i ≤ 2*(2:ℝ)^i*SmallTilt.prob (levelTilt i z) := by
  have ht := levelTilt_range i z hz hz1
  have hchild := AllTiltDisplacement.prob_child_le (levelTilt i z) ht.1 ht.2
  have hnn := SmallTilt.prob_nonneg ((levelTilt i z)^2) (sq_nonneg _)
  change 0 ≤ 2*(2:ℝ)^i*(SmallTilt.prob (levelTilt i z)-
    SmallTilt.prob ((levelTilt i z)^2)) ∧
    2*(2:ℝ)^i*(SmallTilt.prob (levelTilt i z)-
      SmallTilt.prob ((levelTilt i z)^2)) ≤ _
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hchild),
    mul_le_mul_of_nonneg_left (by linarith only [hnn]) (by positivity)⟩

lemma cap_real (d m i : ℕ) (l : ℕ → ℕ) (hi : i < d) (hl : CapOK d m l) :
    (l i:ℝ) ≤ (m:ℝ)/(2:ℝ)^i := by
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)).2
  have h : l i*2^i ≤ m :=
    (Nat.mul_le_mul_right (2^i) (hl i hi)).trans (Nat.div_mul_le_self m (2^i))
  exact_mod_cast h

/-- Same source law for both bounds: E[X] <= 3/2, E[X²] <= 3,
and X² <= p m/2^i * X on the actual carry support. -/
theorem actual_scaled_layer_bounds (d m i : ℕ) (z : ℝ)
    (hi : i < d) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (scaledLag z i) ≤ 3/2 ∧
    jointExpect d m m 0 z (fun l => (scaledLag z i l)^2) ≤ 3 ∧
    jointExpect d m m 0 z (fun l => (scaledLag z i l)^2) ≤
      (3/2)*SmallTilt.prob (levelTilt i z)*(m:ℝ)/(2:ℝ)^i := by
  let p := SmallTilt.prob (levelTilt i z)
  let g := scaledLag z i
  let A := p*(m:ℝ)/(2:ℝ)^i
  have hp : 0 ≤ p := SmallTilt.prob_nonneg _ (levelTilt_range i z hz hz1).1.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h := AllTiltDisplacement.actual_scaled_lag_moments i m 0 z hz hz1
  have h1 : jointExpect d m m 0 z g ≤ 3/2 := by
    change jointExpect d m m 0 z (fun l => p*(l i:ℝ)) ≤ _
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le (fun j => p*(j:ℝ))]
    exact h.1
  have h2 : jointExpect d m m 0 z (fun l => (g l)^2) ≤ 3 := by
    change jointExpect d m m 0 z (fun l => (p*(l i:ℝ))^2) ≤ _
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le (fun j => (p*(j:ℝ))^2)]
    exact h.2
  have hpoint : ∀ l, CapOK d m l → (g l)^2 ≤ A*g l := by
    intro l hl
    have hb : g l ≤ A := by
      change p*(l i:ℝ) ≤ p*(m:ℝ)/(2:ℝ)^i
      calc
        _ ≤ p*((m:ℝ)/(2:ℝ)^i) :=
          mul_le_mul_of_nonneg_left (cap_real d m i l hi hl) hp
        _ = _ := by ring
    have hn : 0 ≤ g l := mul_nonneg hp (Nat.cast_nonneg _)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hb hn
  have h3 := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => (g l)^2) (fun l => A*g l) hpoint
  rw [joint_scale d m m 0 le_rfl z hz.le A g] at h3
  refine ⟨h1,h2,h3.trans ?_⟩
  calc
    _ ≤ A*(3/2) := mul_le_mul_of_nonneg_left h1 hA
    _ = _ := by dsimp [A,p]; ring

/-- Three unnormalized marginal bounds, with the actual cell weight W
dominated by C times the scaled probability. -/
theorem actual_layer_weighted_bounds (d m i : ℕ) (z W C : ℝ)
    (hi : i < d) (hz : 0 < z) (hz1 : z ≤ 1)
    (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hw : W ≤ C*SmallTilt.prob (levelTilt i z)) :
    jointExpect d m m 0 z (weightedLag W i) ≤ C*(3/2) ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (weightedLag W i l)^2)) ≤
      C*Real.sqrt 3 ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (weightedLag W i l)^2)) ≤
      C*Real.sqrt ((3/2)*SmallTilt.prob (levelTilt i z)*(m:ℝ)/(2:ℝ)^i) := by
  let g := scaledLag z i
  let f := weightedLag W i
  have hpoint : ∀ l, f l ≤ C*g l := by
    intro l
    change W*(l i:ℝ) ≤ C*(SmallTilt.prob (levelTilt i z)*(l i:ℝ))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
  have h := actual_scaled_layer_bounds d m i z hi hz hz1
  have h1 := joint_mono_cap d m m 0 le_rfl z hz.le f (fun l => C*g l)
    (fun l _ => hpoint l)
  rw [joint_scale d m m 0 le_rfl z hz.le C g] at h1
  have h2 := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => (f l)^2) (fun l => (C*g l)^2)
    (fun l _ => pow_le_pow_left₀ (mul_nonneg hW (Nat.cast_nonneg _)) (hpoint l) 2)
  simp only [mul_pow] at h2
  rw [joint_scale d m m 0 le_rfl z hz.le (C^2) (fun l => (g l)^2)] at h2
  have hs (Q : ℝ) (hq : jointExpect d m m 0 z (fun l => (g l)^2) ≤ Q) :
      Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2)) ≤ C*Real.sqrt Q := by
    calc
      _ ≤ Real.sqrt (C^2*Q) := Real.sqrt_le_sqrt
        (h2.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg C)))
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left h.1 hC),hs 3 h.2.1,hs _ h.2.2⟩

/-- The sharp cell root, already normalized by sqrt m, is precisely the
root used in #541's tailPayment. P is any directed upper probability. -/
theorem normalized_layer_root (d m i : ℕ) (z W C P : ℝ)
    (hi : i < d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 1)
    (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hw : W ≤ C*SmallTilt.prob (levelTilt i z))
    (hp : SmallTilt.prob (levelTilt i z) ≤ P) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (weightedLag W i l)^2)) /
      Real.sqrt (m:ℝ) ≤ C*Real.sqrt ((3/2)*P/(2:ℝ)^i) := by
  let p := SmallTilt.prob (levelTilt i z)
  have hp0 : 0 ≤ p := SmallTilt.prob_nonneg _ (levelTilt_range i z hz hz1).1.le
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hM := (actual_layer_weighted_bounds d m i z W C hi hz hz1 hW hC hw).2.2
  have he : (3/2)*p*(m:ℝ)/(2:ℝ)^i = ((3/2)*p/(2:ℝ)^i)*(m:ℝ) := by ring
  change _ ≤ C*Real.sqrt ((3/2)*p*(m:ℝ)/(2:ℝ)^i) at hM
  rw [he, Real.sqrt_mul (by positivity : 0 ≤ (3/2)*p/(2:ℝ)^i)] at hM
  apply (div_le_iff₀ (Real.sqrt_pos.2 hm0)).2
  calc
    _ ≤ (C*Real.sqrt ((3/2)*p/(2:ℝ)^i))*Real.sqrt (m:ℝ) := by
      simpa only [mul_assoc] using hM
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
          (by positivity))) hC) (Real.sqrt_nonneg _)

/-- The two remaining row-dependent caps in tailPayment. M is the LOWER
row endpoint. No upper endpoint of the final row band is needed. -/
theorem normalized_layer_lower_row (d m M i : ℕ) (z W C : ℝ)
    (hi : i < d) (hM : 0 < M) (hm : M ≤ m)
    (hz : 0 < z) (hz1 : z ≤ 1) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hw : W ≤ C*SmallTilt.prob (levelTilt i z)) :
    jointExpect d m m 0 z (weightedLag W i)/Real.sqrt (m:ℝ) ≤
      C*((3/2)/Real.sqrt (M:ℝ)) ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (weightedLag W i l)^2))/
      Real.sqrt (m:ℝ) ≤ C*Real.sqrt (3/(M:ℝ)) := by
  have hMp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hMm : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp := hMp.trans_le hMm
  have hMs := Real.sqrt_pos.2 hMp
  have hs := Real.sqrt_le_sqrt hMm
  have h := actual_layer_weighted_bounds d m i z W C hi hz hz1 hW hC hw
  constructor
  · apply (div_le_iff₀ (Real.sqrt_pos.2 hmp)).2
    calc
      _ ≤ C*(3/2) := h.1
      _ = (C*((3/2)/Real.sqrt (M:ℝ)))*Real.sqrt (M:ℝ) := by
        field_simp [hMs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  · apply (div_le_iff₀ (Real.sqrt_pos.2 hmp)).2
    have he : Real.sqrt (3/(M:ℝ))*Real.sqrt (M:ℝ) = Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 3/(M:ℝ))]
      congr 1
      field_simp [hMp.ne']
    calc
      _ ≤ C*Real.sqrt 3 := h.2.1
      _ = (C*Real.sqrt (3/(M:ℝ)))*Real.sqrt (M:ℝ) := by rw [mul_assoc,he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- Finite U only: literal support gives the last cap in tailPayment. -/
theorem normalized_layer_upper_row (d m U i : ℕ) (z W B : ℝ)
    (hi : i < d) (hm : 0 < m) (hu : m ≤ U) (hz : 0 < z)
    (hW : 0 ≤ W) (hw : W ≤ B) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (weightedLag W i l)^2))/
      Real.sqrt (m:ℝ) ≤ B*Real.sqrt (U:ℝ)/(2:ℝ)^i := by
  let w := (2:ℝ)^i
  let K := B*(m:ℝ)/w
  have hB := hW.trans hw
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint : ∀ l, CapOK d m l → (weightedLag W i l)^2 ≤ K^2 := by
    intro l hl
    apply pow_le_pow_left₀ (mul_nonneg hW (Nat.cast_nonneg _)) _ 2
    calc
      _ ≤ B*(l i:ℝ) := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
      _ ≤ B*((m:ℝ)/w) := mul_le_mul_of_nonneg_left (cap_real d m i l hi hl) hB
      _ = K := by dsimp [K]; ring
  have h := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => (weightedLag W i l)^2) (fun _ => K^2) hpoint
  rw [joint_const d m m 0 le_rfl z hz.le] at h
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hK] at hs
  apply (div_le_iff₀ (Real.sqrt_pos.2 hm0)).2
  have hU : (m:ℝ) ≤ (U:ℝ) := by exact_mod_cast hu
  have he : K = (B*Real.sqrt (m:ℝ)/w)*Real.sqrt (m:ℝ) := by
    dsimp [K]
    calc
      _ = B*(Real.sqrt (m:ℝ)^2)/w := by rw [Real.sq_sqrt hm0.le]
      _ = _ := by ring
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hU) hB) hw0.le)
    (Real.sqrt_nonneg _))

lemma tilt_pow (i : ℕ) (z : ℝ) : levelTilt i z = z^(2^i:ℕ) := by
  induction i with
  | zero => simp [levelTilt]
  | succ i ih => rw [levelTilt_step,ih,pow_succ (2:ℕ) i,pow_mul]

/-- Exponentially decreasing envelope on the omitted levels. -/
lemma depth_nine_decay (j : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    (2:ℝ)^(9+j)*levelTilt (9+j) z ≤ (512/10^25:ℝ)*(1/4)^j := by
  have ht0 : levelTilt 9 z ≤ 1/10^25 := by
    rw [tilt_pow]
    refine (pow_le_pow_left₀ hz.le hz1 (2^9:ℕ)).trans ?_
    change (8/9:ℝ)^512 ≤ 1/10^25
    have hnat : 8^512 * 10^25 ≤ (9:ℕ)^512 := by decide +kernel
    have hreal : (8:ℝ)^512 * 10^25 ≤ (9:ℝ)^512 := by exact_mod_cast hnat
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa only [one_mul] using hreal
  have hsmall : ∀ n : ℕ, levelTilt (9+n) z ≤ 1/8 := by
    intro n
    induction n with
    | zero => exact ht0.trans (by norm_num)
    | succ n ih =>
      rw [show 9+(n+1)=9+n+1 by omega,levelTilt_step]
      have h := (levelTilt_range (9+n) z hz (hz1.trans (by norm_num))).1
      nlinarith only [mul_nonneg h.le (sub_nonneg.mpr ih),ih]
  induction j with
  | zero =>
    norm_num at ht0 ⊢
    linarith only [ht0]
  | succ j ih =>
    rw [show 9+(j+1)=9+j+1 by omega,levelTilt_step,pow_succ (2:ℝ) (9+j),
      pow_succ (1/4:ℝ) j]
    let t := levelTilt (9+j) z
    have ht := (levelTilt_range (9+j) z hz (hz1.trans (by norm_num))).1
    have hh : 2*t^2 ≤ t/4 := by
      dsimp [t]
      nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr (hsmall j))]
    calc
      _ = (2:ℝ)^(9+j)*(2*t^2) := by dsimp [t]; ring
      _ ≤ (2:ℝ)^(9+j)*(t/4) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ((2:ℝ)^(9+j)*t)/4 := by ring
      _ ≤ _ := by linarith only [ih]

/-- Each omitted level costs at most 1e-10 * 2^(-j) in the actual
normalized L2 norm. This is much smaller than the existing 1e-9 pad. -/
theorem normalized_high_layer (d m j : ℕ) (z : ℝ)
    (hi : 9+j < d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    Real.sqrt (jointExpect d m m 0 z
      (fun l => (weightedLag (weight z (9+j)) (9+j) l)^2))/Real.sqrt (m:ℝ) ≤
      (1/10^10:ℝ)*(1/2)^j := by
  let i := 9+j
  let w := (2:ℝ)^i
  let t := levelTilt i z
  have hzle : z ≤ 1 := hz1.trans (by norm_num)
  have ht : 0 < t := (levelTilt_range i z hz hzle).1
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hW := weight_bounds i z hz hzle
  have h := normalized_layer_root d m i z (weight z i) (2*w) t hi hm hz hzle
    hW.1 (by positivity) hW.2 (AllTiltDisplacement.prob_le_tilt t ht.le)
  let A := 2*w*Real.sqrt ((3/2)*t/w)
  let B := (1/10^10:ℝ)*(1/2)^j
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAsq : A^2 = 6*w*t := by
    dsimp [A]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (3/2)*t/w)]
    field_simp [hw0.ne']
    ring
  have hBsq : B^2 = (1/10^20:ℝ)*(1/4)^j := by
    dsimp [B]
    rw [mul_pow,show ((1/2:ℝ)^j)^2=(1/4:ℝ)^j by
      rw [pow_two,← mul_pow]; norm_num]
    ring
  have hd := depth_nine_decay j z hz hz1
  have hd' : w*t ≤ (512/10^25:ℝ)*(1/4)^j := hd
  have hab : A^2 ≤ B^2 := by
    rw [hAsq,hBsq]
    have hc := mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 6)
    have hh : (0:ℝ) ≤ (1/4:ℝ)^j := by positivity
    nlinarith only [hc,hh]
  have hs := Real.sqrt_le_sqrt hab
  rw [Real.sqrt_sq hA,Real.sqrt_sq hB] at hs
  exact h.trans hs

def highLoss (n : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ j ∈ range n, weightedLag (weight z (9+j)) (9+j) l

/-- Close the exact depth-nine pad, for arbitrary exhausting depth and
arbitrarily large m. Minkowski is applied on the literal joint law. -/
theorem normalized_high_suffix (d n m : ℕ) (z : ℝ)
    (hd : 9+n ≤ d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    jointExpect d m m 0 z (highLoss n z)/Real.sqrt (m:ℝ) ≤ 1/10^9 ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (highLoss n z l)^2))/
      Real.sqrt (m:ℝ) ≤ 1/10^9 := by
  have hms : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  let f := fun j => weightedLag (weight z (9+j)) (9+j)
  let b := fun j : ℕ => (1/10^10:ℝ)*(1/2)^j
  have hM := OuterDependentMoments.joint_minkowski_finset (range n) d m m 0
    le_rfl z hz.le f
  have hsum : ∑ j ∈ range n, Real.sqrt
      (jointExpect d m m 0 z (fun l => (f j l)^2)) ≤
      ∑ j ∈ range n, b j*Real.sqrt (m:ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    exact (div_le_iff₀ hms).mp (normalized_high_layer d m j z
      (by have := mem_range.mp hj; omega) hm hz hz1)
  rw [← Finset.sum_mul] at hsum
  have hb := AllTiltDisplacement.finite_decay_sum b n
    (fun j => by dsimp [b]; positivity) (by intro j; dsimp [b]; rw [pow_succ]; exact le_of_eq (by ring))
  have hb' : ∑ j ∈ range n,b j ≤ (1/10^9:ℝ) := by
    calc
      _ ≤ 2*b 0 := hb
      _ ≤ _ := by norm_num [b]
  have hL2 : Real.sqrt (jointExpect d m m 0 z (fun l => (highLoss n z l)^2))/
      Real.sqrt (m:ℝ) ≤ 1/10^9 := by
    apply (div_le_iff₀ hms).2
    exact hM.trans (hsum.trans (mul_le_mul_of_nonneg_right hb' hms.le))
  have hL1 := OuterDependentMoments.joint_expect_le_sqrt_sq d m m 0
    le_rfl z hz.le (highLoss n z)
  exact ⟨(div_le_div_of_nonneg_right hL1 hms.le).trans hL2,hL2⟩


/-- Exactly the coefficient c in the old ledger, prior to rational
rounding. In the pLo=0 branch the universal weight <=2w*p suffices. -/
def cellC (i : ℕ) (B pLo : ℝ) : ℝ :=
  if pLo=0 then 2*(2:ℝ)^i else min (2*(2:ℝ)^i) (B/pLo)

theorem cellC_bounds (i : ℕ) (z B pLo : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hlo : 0 ≤ pLo)
    (hp : pLo ≤ SmallTilt.prob (levelTilt i z))
    (hB : weight z i ≤ B) :
    0 ≤ cellC i B pLo ∧
      weight z i ≤ cellC i B pLo*SmallTilt.prob (levelTilt i z) := by
  have h := weight_bounds i z hz hz1
  have hB0 := h.1.trans hB
  have hP : 0 ≤ SmallTilt.prob (levelTilt i z) := hlo.trans hp
  by_cases h0 : pLo=0
  · rw [cellC,ite_eq_left h0]
    exact ⟨by positivity,h.2⟩
  · have hpos : 0 < pLo := lt_of_le_of_ne hlo (Ne.symm h0)
    rw [cellC,ite_eq_right h0]
    have hb : weight z i ≤ (B/pLo)*SmallTilt.prob (levelTilt i z) := by
      calc
        _ ≤ B := hB
        _ = (B/pLo)*pLo := by rw [div_mul_cancel₀ _ h0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (div_nonneg hB0 hlo)
    exact ⟨le_min (by positivity) (div_nonneg hB0 hlo),
      by
        by_cases hc : 2*(2:ℝ)^i ≤ B/pLo
        · rw [min_eq_left hc]
          exact h.2
        · rw [min_eq_right (le_of_not_ge hc)]
          exact hb⟩

/-- Simultaneous first and L2 bounds by the unrounded formula used for
rows h through 8. Their minima may be taken independently. -/
theorem normalized_cell_tail (d m M i : ℕ) (z B pLo pHi : ℝ)
    (hi : i < d) (hM : 0 < M) (hm : M ≤ m) (hz : 0 < z) (hz1 : z ≤ 1)
    (hlo : 0 ≤ pLo) (hpLo : pLo ≤ SmallTilt.prob (levelTilt i z))
    (hpHi : SmallTilt.prob (levelTilt i z) ≤ pHi)
    (hB : weight z i ≤ B) :
    let C := cellC i B pLo
    let f := weightedLag (weight z i) i
    let R := Real.sqrt ((3/2)*pHi/(2:ℝ)^i)
    jointExpect d m m 0 z f / Real.sqrt (m:ℝ) ≤
      C*min ((3/2)/Real.sqrt (M:ℝ)) R ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2))/Real.sqrt (m:ℝ) ≤
      C*min (Real.sqrt (3/(M:ℝ))) R := by
  let C := cellC i B pLo
  let f := weightedLag (weight z i) i
  let R := Real.sqrt ((3/2)*pHi/(2:ℝ)^i)
  have h := cellC_bounds i z B pLo hz hz1 hlo hpLo hB
  have hw := (weight_bounds i z hz hz1).1
  have hm0 : 0 < m := lt_of_lt_of_le hM hm
  have hr := normalized_layer_root d m i z (weight z i) C pHi hi hm0 hz hz1
    hw h.1 h.2 hpHi
  have hl := normalized_layer_lower_row d m M i z (weight z i) C hi hM hm hz hz1
    hw h.1 h.2
  have hE := OuterDependentMoments.joint_expect_le_sqrt_sq d m m 0 le_rfl z hz.le f
  have hfirst : jointExpect d m m 0 z f/Real.sqrt (m:ℝ) ≤ C*R :=
    (div_le_div_of_nonneg_right hE (Real.sqrt_nonneg _)).trans hr
  dsimp only
  constructor
  · by_cases ha : (3/2)/Real.sqrt (M:ℝ) ≤ R
    · rw [min_eq_left ha]
      exact hl.1
    · rw [min_eq_right (le_of_not_ge ha)]
      exact hfirst
  · by_cases ha : Real.sqrt (3/(M:ℝ)) ≤ R
    · rw [min_eq_left ha]
      exact hl.2
    · rw [min_eq_right (le_of_not_ge ha)]
      exact hr

lemma literal_meanLoss_sum (d : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss d z l = ∑ i ∈ range d, weightedLag (weight z i) i l := by
  unfold meanLoss
  apply Finset.sum_congr rfl
  intro i _
  unfold weightedLag weight
  ring

/-- The highLoss in the pad theorem is literally the omitted part of the
same meanLoss as #534 and #542, not a new proxy random variable. -/
theorem meanLoss_split_nine (n : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss (9+n) z l = meanLoss 9 z l+highLoss n z l := by
  induction n with
  | zero => simp [highLoss]
  | succ n ih =>
    rw [literal_meanLoss_sum (9+(n+1)),show 9+(n+1)=9+n+1 by omega,
      Finset.sum_range_succ,← literal_meanLoss_sum (9+n),ih]
    unfold highLoss
    rw [Finset.sum_range_succ]
    ring

end

#print axioms cellC_bounds
#print axioms normalized_cell_tail
#print axioms meanLoss_split_nine
#print axioms actual_scaled_layer_bounds
#print axioms normalized_layer_root
#print axioms normalized_layer_lower_row
#print axioms normalized_layer_upper_row
#print axioms normalized_high_suffix

end Swarm.BBFM7.ModerateNormalizedSuffix
