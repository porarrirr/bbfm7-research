import Swarm.Contributions.BBFM7ModerateNormalizedSuffix

/-!
Uniform high-depth deterministic polar budgets. These are the exact
unrounded coefficient expressions used in the moderate scalar ledger:
V for reference variance/m, Q for reference quartic cost/m and J for
the maximum of the two actual cubic phase costs/m. The nine retained
rows and their rounding are separate obligations. No cell or finite m
upper bound is assumed.
-/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateHighPolarTail
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ModerateNormalizedSuffix

noncomputable section
set_option maxHeartbeats 2000000

def W (j : ℕ) : ℝ := (2:ℝ)^(9+j)
def T (z : ℝ) (j : ℕ) : ℝ := levelTilt (9+j) z
def den (p a : ℝ) : ℝ := 1-variance p*min 4 (a^2)
def V (z : ℝ) (j : ℕ) : ℝ := 2*W j*variance (probability (T z j))
def Q (z a : ℝ) (j : ℕ) : ℝ :=
  W j^3*(variance (probability (T z j)))^2 /
    den (probability (T z j)) (W j*a)
def J (z a : ℝ) (j : ℕ) : ℝ :=
  let p := probability (T z j)
  let q := probability ((T z j)^2)
  W j^2 * max (2*variance p*(1-2*p)/den p (W j*a))
    (8*variance q*(1-2*q)/den q (2*W j*a))

lemma W_pos (j : ℕ) : 0 < W j := by unfold W; positivity

lemma W_one_le (j : ℕ) : 1 ≤ W j := by
  have h : 0 < (2:ℕ)^(9+j) := by positivity
  have h' : 1 ≤ (2:ℕ)^(9+j) := by omega
  unfold W
  exact_mod_cast h'

lemma T_pos (z : ℝ) (j : ℕ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    0 < T z j := (levelTilt_range (9+j) z hz (hz1.trans (by norm_num))).1

lemma quarter_pow_le_one (j : ℕ) : (1/4:ℝ)^j ≤ 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    linarith only [ih]

lemma high_small (z : ℝ) (j : ℕ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    T z j ≤ 1/8 ∧ W j*T z j ≤ 1 := by
  have hd : W j*T z j ≤ (512/10^25:ℝ)*(1/4)^j :=
    depth_nine_decay j z hz hz1
  have hdec : (512/10^25:ℝ)*(1/4)^j ≤ 512/10^25 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (quarter_pow_le_one j)
        (by norm_num : 0 ≤ (512/10^25:ℝ))
  have hb := hd.trans hdec
  have ht := T_pos z j hz hz1
  have hw : T z j ≤ W j*T z j := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (W_one_le j) ht.le
  exact ⟨(hw.trans hb).trans (by norm_num),hb.trans (by norm_num)⟩

/-- From the already audited depth-nine decay, a quadratic-stride
envelope with a summable geometric ratio of exactly one half. -/
theorem high_square_envelope (z : ℝ) (j : ℕ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    W j^2*T z j ≤ (262144/10^25:ℝ)*(1/2)^j := by
  have hd : W j*T z j ≤ (512/10^25:ℝ)*(1/4)^j :=
    depth_nine_decay j z hz hz1
  have hw : W j = 512*(2:ℝ)^j := by
    unfold W
    rw [pow_add]
    norm_num
  have hp : (2:ℝ)^j*(1/4:ℝ)^j = (1/2:ℝ)^j := by
    rw [← mul_pow]
    norm_num
  calc
    _ = W j*(W j*T z j) := by ring
    _ ≤ W j*((512/10^25:ℝ)*(1/4)^j) :=
      mul_le_mul_of_nonneg_left hd (W_pos j).le
    _ = _ := by rw [hw,← hp]; ring

theorem high_square_sum (n : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    (∑ j ∈ range n, W j^2*T z j) ≤ 524288/10^25 := by
  let b := fun j : ℕ => (262144/10^25:ℝ)*(1/2)^j
  have h : (∑ j ∈ range n, W j^2*T z j) ≤ ∑ j ∈ range n, b j :=
    Finset.sum_le_sum (fun j _ => high_square_envelope z j hz hz1)
  have hb := AllTiltDisplacement.finite_decay_sum b n
    (fun j => by dsimp [b]; positivity)
    (by intro j; dsimp [b]; rw [pow_succ]; exact le_of_eq (by ring))
  exact h.trans (hb.trans (by norm_num [b]))

lemma probability_le_t (t : ℝ) (ht : 0 ≤ t) : probability t ≤ t := by
  unfold probability
  apply (div_le_iff₀ (show 0 < 1+t by linarith)).2
  nlinarith only [sq_nonneg t]

/-- A common local envelope valid for every angular argument, including
the exterior arc. The denominator cannot approach zero at omitted
levels, regardless of the phase stride. -/
lemma low_probability_rates (p t a : ℝ) (ht : 0 ≤ t) (ht8 : t ≤ 1/8)
    (hp : 0 ≤ p) (hpt : p ≤ t) :
    0 ≤ variance p ∧ variance p ≤ t ∧ (1/2:ℝ) ≤ den p a ∧
    (variance p)^2/den p a ≤ 2*t^2 ∧
    variance p*(1-2*p)/den p a ≤ 2*t := by
  have hv0 := variance_nonneg' p hp (show p ≤ 1 by linarith)
  have hv := (variance_le_prob p).trans hpt
  have hm := mul_le_mul_of_nonneg_left (min_le_left (4:ℝ) (a^2)) hv0
  have hd : (1/2:ℝ) ≤ den p a := by
    unfold den
    linarith only [hm,hv,ht8]
  have hd0 : 0 < den p a := by linarith
  refine ⟨hv0,hv,hd,?_,?_⟩
  · apply (div_le_iff₀ hd0).2
    have hsq := pow_le_pow_left₀ hv0 hv 2
    have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*t^2 by positivity)
    nlinarith only [hsq,hmul]
  · apply (div_le_iff₀ hd0).2
    have hn := mul_le_mul_of_nonneg_left (show 1-2*p ≤ 1 by linarith) hv0
    have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*t by positivity)
    linarith only [hn,hmul,hv]

/-- All three literal normalized row rates are bounded by one common
summable envelope. The maximum in the phase rate covers merged and
unmerged factors without averaging or assuming independent lags. -/
theorem high_row_rates (z a : ℝ) (j : ℕ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    V z j ≤ 16*(W j^2*T z j) ∧
    Q z a j ≤ 16*(W j^2*T z j) ∧
    J z a j ≤ 16*(W j^2*T z j) := by
  let w := W j
  let t := T z j
  let p := probability t
  let q := probability (t^2)
  have hw : 0 < w := W_pos j
  have hw1 : 1 ≤ w := W_one_le j
  have ht : 0 < t := T_pos z j hz hz1
  have hs := high_small z j hz hz1
  have ht8 : t ≤ 1/8 := hs.1
  have hwt : w*t ≤ 1 := hs.2
  have hp0 : 0 ≤ p := (probability_bounds t ht.le).1
  have hp : p ≤ t := probability_le_t t ht.le
  have hq0 : 0 ≤ q := (probability_bounds (t^2) (sq_nonneg t)).1
  have hq : q ≤ t := (probability_le_t (t^2) (sq_nonneg t)).trans
    (by nlinarith only [mul_nonneg ht.le (show 0 ≤ 1-t by linarith)])
  have hP := low_probability_rates p t (w*a) ht.le ht8 hp0 hp
  have hQ := low_probability_rates q t (2*w*a) ht.le ht8 hq0 hq
  have hw2t : 0 ≤ w^2*t := by positivity
  refine ⟨?_,?_,?_⟩
  · change 2*w*variance p ≤ 16*(w^2*t)
    have hv := mul_le_mul_of_nonneg_left hP.2.1 (show 0 ≤ 2*w by positivity)
    have hstep := mul_le_mul_of_nonneg_right hw1 (show 0 ≤ w*t by positivity)
    nlinarith only [hv,hstep,hw2t]
  · change w^3*(variance p)^2/den p (w*a) ≤ 16*(w^2*t)
    calc
      _ = w^3*((variance p)^2/den p (w*a)) := by ring
      _ ≤ w^3*(2*t^2) := mul_le_mul_of_nonneg_left hP.2.2.2.1 (by positivity)
      _ = 2*(w^2*t)*(w*t) := by ring
      _ ≤ 2*(w^2*t)*1 := mul_le_mul_of_nonneg_left hwt (by positivity)
      _ ≤ _ := by linarith only [hw2t]
  · change w^2 * max (2*variance p*(1-2*p)/den p (w*a))
        (8*variance q*(1-2*q)/den q (2*w*a)) ≤ 16*(w^2*t)
    have h1 : 2*variance p*(1-2*p)/den p (w*a) ≤ 16*t := by
      calc
        _ = 2*(variance p*(1-2*p)/den p (w*a)) := by ring
        _ ≤ 2*(2*t) := mul_le_mul_of_nonneg_left hP.2.2.2.2 (by norm_num)
        _ ≤ _ := by linarith
    have h2 : 8*variance q*(1-2*q)/den q (2*w*a) ≤ 16*t := by
      calc
        _ = 8*(variance q*(1-2*q)/den q (2*w*a)) := by ring
        _ ≤ 8*(2*t) := mul_le_mul_of_nonneg_left hQ.2.2.2.2 (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ w^2*(16*t) := mul_le_mul_of_nonneg_left (max_le h1 h2) (sq_nonneg w)
      _ = _ := by ring

/-- The existing 10^-12 pad suffices separately for the variance,
quartic amplitude and cubic phase tails, with a margin of six orders
of magnitude. The result holds for every finite suffix length. -/
theorem high_rates_pad (n : ℕ) (z a : ℝ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    (∑ j ∈ range n, V z j) ≤ 1/10^12 ∧
    (∑ j ∈ range n, Q z a j) ≤ 1/10^12 ∧
    (∑ j ∈ range n, J z a j) ≤ 1/10^12 := by
  have lift (f : ℕ → ℝ) (hf : ∀ j, f j ≤ 16*(W j^2*T z j)) :
      (∑ j ∈ range n, f j) ≤ 1/10^12 := by
    calc
      _ ≤ ∑ j ∈ range n, 16*(W j^2*T z j) :=
        Finset.sum_le_sum (fun j _ => hf j)
      _ = 16*(∑ j ∈ range n, W j^2*T z j) := by rw [Finset.mul_sum]
      _ ≤ 16*(524288/10^25:ℝ) :=
        mul_le_mul_of_nonneg_left (high_square_sum n z hz hz1) (by norm_num)
      _ ≤ _ := by norm_num
  exact ⟨lift (V z) (fun j => (high_row_rates z a j hz hz1).1),
    lift (Q z a) (fun j => (high_row_rates z a j hz hz1).2.1),
    lift (J z a) (fun j => (high_row_rates z a j hz hz1).2.2)⟩

end
#print axioms high_square_envelope
#print axioms high_square_sum
#print axioms low_probability_rates
#print axioms high_row_rates
#print axioms high_rates_pad
end Swarm.BBFM7.ModerateHighPolarTail
