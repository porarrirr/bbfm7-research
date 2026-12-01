import Swarm.Contributions.BBFM7TruncatedGeometricComparison
import Swarm.Contributions.BBFM7ActualSignedArc128

/-! Saturated decoding of the *actual* conditional excesses.  The comparison
product may have infeasible excesses, so decoding uses natural subtraction.
The row-independent comparison retains integer carries instead of paying
a separate affine floor-lag envelope.  The endpoint is on the literal
signed displacement used by the small-tilt Fourier argument. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ExcessDecoder

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath ActualSignedArc128

noncomputable section

/-- Remaining prefix a-e, saturated at zero, determines both the lag
and the next prefix. Truncate the output to the same depth as jointExpect. -/
def decode : ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, _, _, _ => fun _ => 0
  | d+1, m, a, e =>
      consLag (m-(a-e 0))
        (decode d (m/2) ((a-e 0)/2) (fun i => e (i+1)))

lemma decode_cons (d m a e : ℕ) (t : ℕ → ℕ) :
    decode (d+1) m a (consLag e t) =
      consLag (m-(a-e)) (decode d (m/2) ((a-e)/2) t) := rfl

theorem decode_mono (d m a a' : ℕ) (e e' : ℕ → ℕ)
    (ha : a' ≤ a) (he : ∀ i, e i ≤ e' i) :
    ∀ i, decode d m a e i ≤ decode d m a' e' i := by
  induction d generalizing m a a' e e' with
  | zero =>
    intro i
    exact le_rfl
  | succ d ih =>
    have h : a'-e' 0 ≤ a-e 0 := by
      have hh := he 0
      omega
    intro i
    cases i with
    | zero =>
      change m-(a-e 0) ≤ m-(a'-e' 0)
      omega
    | succ i =>
      change decode d (m/2) ((a-e 0)/2) (fun j => e (j+1)) i ≤
        decode d (m/2) ((a'-e' 0)/2) (fun j => e' (j+1)) i
      exact ih (m/2) ((a-e 0)/2) ((a'-e' 0)/2)
        (fun j => e (j+1)) (fun j => e' (j+1))
        (by omega) (fun j => he (j+1)) i

/-- Equality on the true support, not merely on the capacity upper bound. -/
lemma conditional_congr_support (m a : ℕ) (z : ℝ)
    (ha : a ≤ m) (f g : ℕ → ℝ)
    (h : ∀ l, m-a ≤ l → l ≤ m → f l = g l) :
    conditional m a 0 z f = conditional m a 0 z g := by
  unfold conditional
  have hnum :
      weighted (excessWeight m a 0 z) (fun i => f (m-a+i)) (a-0+1) =
        weighted (excessWeight m a 0 z) (fun i => g (m-a+i)) (a-0+1) := by
    unfold weighted
    apply Finset.sum_congr rfl
    intro i hi
    have hii := Finset.mem_range.mp hi
    change excessWeight m a 0 z i * f (m-a+i) =
      excessWeight m a 0 z i * g (m-a+i)
    rw [h (m-a+i) (by omega) (by omega)]
  rw [hnum]

/-- Exact pushforward of the true law. This proves, rather than assumes,
that recovering lags from the conditional excesses preserves expectation. -/
theorem actualExcessJoint_decode (d m a : ℕ) (z : ℝ)
    (f : (ℕ → ℕ) → ℝ) (ha : a ≤ m) :
    actualExcessJoint d m a z (fun e => f (decode d m a e)) =
      jointExpect d m a 0 z f := by
  induction d generalizing m a z f with
  | zero => rfl
  | succ d ih =>
    simp only [actualExcessJoint, jointExpect]
    apply conditional_congr_support m a z ha
    intro l hlo hhi
    have hrem : a-(l-(m-a)) = m-l := by omega
    have hlag : m-(m-l) = l := by omega
    simp only [decode_cons, hrem, hlag]
    exact ih (m/2) ((m-l)/2) (z^2) (fun t => f (consLag l t)) (by omega)

/-- Monotone lag payoffs are dominated by the decoded independent
comparison, without assuming independence of actual lags. -/
theorem actual_lag_product_le (d m : ℕ) (z : ℝ)
    (r : ℕ → ℝ) (K : ℕ → ℕ) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ r i)
    (hK : ∀ i < d, levelRow i m ≤ K i)
    (hR : ∀ i < d, rho (levelTilt i z) ≤ r i)
    (f : (ℕ → ℕ) → ℝ) (hf : CoordMono f) :
    jointExpect d m m 0 z f ≤
      geomJoint d r K (fun e => f (decode d m m e)) := by
  rw [← actualExcessJoint_decode d m m z f le_rfl]
  apply actual_excess_product_le d m m z r K le_rfl hz hr hK hR
  intro e e' he
  exact hf _ _ (decode_mono d m m m e e' le_rfl he)

/-- Row-independent upper process: take the worst parity of the
integer carry and the upper capacity at each level. -/
def upperLag : ℕ → (ℕ → ℕ) → ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, _, _, _ => fun _ => 0
  | d+1, K, p, e =>
      let l := min (K 0) ((p+1)/2+e 0)
      consLag l (upperLag d (fun i => K (i+1)) l (fun i => e (i+1)))

lemma upperLag_cons (d : ℕ) (K : ℕ → ℕ) (p e : ℕ) (t : ℕ → ℕ) :
    upperLag (d+1) K p (consLag e t) =
      consLag (min (K 0) ((p+1)/2+e))
        (upperLag d (fun i => K (i+1)) (min (K 0) ((p+1)/2+e)) t) := rfl

/-- Integer carries, including saturation and arbitrary infeasible
comparison excesses, are bounded uniformly by the upper process. -/
theorem decode_le_upper (d m a : ℕ) (K : ℕ → ℕ) (p : ℕ)
    (e : ℕ → ℕ) (ha : a ≤ m) (hp : m-a ≤ (p+1)/2)
    (hK : ∀ i < d, levelRow i m ≤ K i) :
    ∀ i, decode d m a e i ≤ upperLag d K p e i := by
  induction d generalizing m a K p e with
  | zero =>
    intro i
    exact le_rfl
  | succ d ih =>
    have hK0 : m ≤ K 0 := hK 0 (Nat.zero_lt_succ d)
    have h0 : m-(a-e 0) ≤ min (K 0) ((p+1)/2+e 0) := by
      apply le_min
      · exact (Nat.sub_le _ _).trans hK0
      · omega
    have hrem : a-e 0 ≤ m := by omega
    have hcarry : m/2-(a-e 0)/2 ≤ (m-(a-e 0)+1)/2 := by omega
    have hnext : m/2-(a-e 0)/2 ≤
        (min (K 0) ((p+1)/2+e 0)+1)/2 := by omega
    intro i
    cases i with
    | zero => exact h0
    | succ i =>
      change decode d (m/2) ((a-e 0)/2) (fun j => e (j+1)) i ≤
        upperLag d (fun j => K (j+1)) (min (K 0) ((p+1)/2+e 0))
          (fun j => e (j+1)) i
      exact ih (m/2) ((a-e 0)/2) (fun j => K (j+1))
        (min (K 0) ((p+1)/2+e 0)) (fun j => e (j+1)) (by omega)
        hnext (fun j hj => hK (j+1) (by omega)) i

def lossCoeff (lam z : ℝ) (i : ℕ) : ℝ :=
  lam*(2*(2:ℝ)^i*(probability (levelTilt i z)-probability ((levelTilt i z)^2)))

def scaledLoss (d : ℕ) (lam z : ℝ) (l : ℕ → ℕ) : ℝ :=
  lam * meanLoss d z l

lemma lossCoeff_nonneg (lam z : ℝ) (hl : 0 ≤ lam) (hz : 0 < z)
    (hz1 : z ≤ 1) (i : ℕ) : 0 ≤ lossCoeff lam z i := by
  have ht := levelTilt_range i z hz hz1
  have hsq : (levelTilt i z)^2 ≤ levelTilt i z := by
    nlinarith only [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)]
  have hd := sub_nonneg.mpr (prob_mono' _ _ (sq_nonneg _) hsq)
  unfold lossCoeff
  exact mul_nonneg hl (mul_nonneg (by positivity) hd)

lemma scaledLoss_eq_sum (d : ℕ) (lam z : ℝ) (l : ℕ → ℕ) :
    scaledLoss d lam z l = ∑ i ∈ range d, lossCoeff lam z i*(l i:ℝ) := by
  unfold scaledLoss meanLoss lossCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma scaledLoss_mono (d : ℕ) (lam z : ℝ) (hl : 0 ≤ lam) (hz : 0 < z)
    (hz1 : z ≤ 1) (l l' : ℕ → ℕ) (h : ∀ i, l i ≤ l' i) :
    scaledLoss d lam z l ≤ scaledLoss d lam z l' := by
  simp only [scaledLoss_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h i)
    (lossCoeff_nonneg lam z hl hz hz1 i)

lemma scaledLoss_nonneg (d : ℕ) (lam z : ℝ) (hl : 0 ≤ lam) (hz : 0 < z)
    (hz1 : z ≤ 1) (l : ℕ → ℕ) : 0 ≤ scaledLoss d lam z l :=
  mul_nonneg hl (meanLoss_nonneg d z hz hz1 l)

def upperScore (d : ℕ) (K : ℕ → ℕ) (c : ℕ → ℝ) (p : ℕ)
    (e : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range d, c i*(upperLag d K p e i:ℝ)

lemma upperScore_cons (d : ℕ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (p e : ℕ) (t : ℕ → ℕ) :
    upperScore (d+1) K c p (consLag e t) =
      c 0*((min (K 0) ((p+1)/2+e):ℕ):ℝ)+
        upperScore d (fun i => K (i+1)) (fun i => c (i+1))
          (min (K 0) ((p+1)/2+e)) t := by
  unfold upperScore
  rw [Finset.sum_range_succ']
  simp only [upperLag_cons, consLag, add_comm]

lemma scaledLoss_decode_le_score (d m : ℕ) (lam z : ℝ) (hl : 0 ≤ lam)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (K : ℕ → ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ)
    (hK : ∀ i < d, levelRow i m ≤ K i)
    (hc : ∀ i < d, lossCoeff lam z i ≤ c i) :
    scaledLoss d lam z (decode d m m e) ≤ upperScore d K c 0 e := by
  rw [scaledLoss_eq_sum]
  unfold upperScore
  apply Finset.sum_le_sum
  intro i hi
  have hci := hc i (Finset.mem_range.mp hi)
  have hnon := lossCoeff_nonneg lam z hl hz hz1 i
  have hbound := decode_le_upper d m m K 0 e le_rfl (by omega) hK i
  exact mul_le_mul hci (by exact_mod_cast hbound) (Nat.cast_nonneg _)
    (hnon.trans hci)

/-- Recurrence with just the previous lag and accumulated score as state.
The comparator coordinates are independent, not the true source lags. -/
def scoreEval : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → (ℕ → ℝ) →
    ℕ → ℝ → (ℝ → ℝ) → ℝ
  | 0, _, _, _, _, x, f => f x
  | d+1, r, K, c, p, x, f =>
      geomExpect (r 0) (K 0) (fun e =>
        let l := min (K 0) ((p+1)/2+e)
        scoreEval d (fun i => r (i+1)) (fun i => K (i+1))
          (fun i => c (i+1)) l (x+c 0*(l:ℝ)) f)

theorem scoreEval_eq (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (c : ℕ → ℝ) (p : ℕ) (x : ℝ) (f : ℝ → ℝ) :
    scoreEval d r K c p x f =
      geomJoint d r K (fun e => f (x+upperScore d K c p e)) := by
  induction d generalizing r K c p x with
  | zero => simp [scoreEval, geomJoint, upperScore]
  | succ d ih =>
    simp only [scoreEval, geomJoint]
    apply congrArg (geomExpect (r 0) (K 0))
    funext e
    rw [ih]
    apply congrArg (geomJoint d (fun i => r (i+1)) (fun i => K (i+1)))
    funext t
    simp only [upperScore_cons, add_assoc]

/-- Actual source displacement, reduced to row-independent scalar
bounds on capacity, likelihood ratio and the literal loss coefficient.
There is no assumed coupling or floor-lag affine-error hypothesis. -/
theorem source_score_comparison (d m : ℕ) (lam z : ℝ)
    (hl : 0 ≤ lam) (hz : 0 < z) (hz1 : z ≤ 1)
    (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hK : ∀ i < d, levelRow i m ≤ K i)
    (hR : ∀ i < d, rho (levelTilt i z) ≤ r i)
    (hc : ∀ i < d, lossCoeff lam z i ≤ c i)
    (f : ℝ → ℝ) (hf : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y) :
    jointExpect d m m 0 z (fun l => f (scaledLoss d lam z l)) ≤
      scoreEval d r K c 0 0 f := by
  have h1 := actual_lag_product_le d m z r K hz hr hK hR
    (fun l => f (scaledLoss d lam z l)) (by
      intro l l' h
      exact hf _ _ (scaledLoss_nonneg d lam z hl hz hz1 l)
        (scaledLoss_mono d lam z hl hz hz1 l l' h))
  have h2 := geomJoint_mono d r K hr
    (fun e => f (scaledLoss d lam z (decode d m m e)))
    (fun e => f (upperScore d K c 0 e)) (by
      intro e
      exact hf _ _ (scaledLoss_nonneg d lam z hl hz hz1 _)
        (scaledLoss_decode_le_score d m lam z hl hz hz1 K c e hK hc))
  rw [scoreEval_eq]
  simpa only [zero_add] using h1.trans h2

def signedEnvelope (x : ℝ) : ℝ := max 16 ((x-4)^2)
def adverse (x : ℝ) : ℝ := max 0 (x-4)
def adverseSquare (x : ℝ) : ℝ := (adverse x)^2

lemma signedEnvelope_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    signedEnvelope x ≤ signedEnvelope y := by
  unfold signedEnvelope
  apply max_le (le_max_left _ _)
  by_cases h8 : x ≤ 8
  · have h : (x-4)^2 ≤ 16 := by
      nlinarith only [mul_nonneg hx (sub_nonneg.mpr h8)]
    exact h.trans (le_max_left _ _)
  · have h : (x-4)^2 ≤ (y-4)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy)
        (show 0 ≤ y+x-8 by linarith)]
    exact h.trans (le_max_right _ _)

lemma adverse_mono (x y : ℝ) (hxy : x ≤ y) : adverse x ≤ adverse y :=
  max_le_max le_rfl (sub_le_sub_right hxy 4)

lemma adverseSquare_mono (x y : ℝ) (hxy : x ≤ y) :
    adverseSquare x ≤ adverseSquare y := by
  have h := adverse_mono x y hxy
  have hx : 0 ≤ adverse x := le_max_left _ _
  have hy : 0 ≤ adverse y := hx.trans h
  unfold adverseSquare
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hy hx)]

/-- All three actual signed-deficit payments in the shift-four certificate.
The right-hand sides are scalar finite-state expectations, not hypotheses
about actual paths or external numerical results. -/
theorem actual_signed_deficit_budgets (d m : ℕ) (lam z : ℝ)
    (hl : 0 ≤ lam) (hz : 0 < z) (hz1 : z ≤ 1)
    (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hK : ∀ i < d, levelRow i m ≤ K i)
    (hR : ∀ i < d, rho (levelTilt i z) ≤ r i)
    (hc : ∀ i < d, lossCoeff lam z i ≤ c i) :
    (jointExpect d m m 0 z (fun l => (lam*meanLoss d z l-4)^2) ≤
      scoreEval d r K c 0 0 signedEnvelope) ∧
    (jointExpect d m m 0 z (fun l => max 0 (lam*meanLoss d z l-4)) ≤
      scoreEval d r K c 0 0 adverse) ∧
    (jointExpect d m m 0 z (fun l => (max 0 (lam*meanLoss d z l-4))^2) ≤
      scoreEval d r K c 0 0 adverseSquare) := by
  have h1 := source_score_comparison d m lam z hl hz hz1 r K c hr hK hR hc
    signedEnvelope signedEnvelope_mono
  have h2 := source_score_comparison d m lam z hl hz hz1 r K c hr hK hR hc
    adverse (fun x y _ h => adverse_mono x y h)
  have h3 := source_score_comparison d m lam z hl hz hz1 r K c hr hK hR hc
    adverseSquare (fun x y _ h => adverseSquare_mono x y h)
  refine ⟨?_, ?_, ?_⟩
  · exact (joint_mono d m m 0 le_rfl z hz.le
      (fun l => (scaledLoss d lam z l-4)^2)
      (fun l => signedEnvelope (scaledLoss d lam z l))
      (fun l => le_max_right _ _)).trans h1
  · exact h2
  · exact h3

/-- Once the accumulated score crosses eight, all three payoffs have
nonnegative polynomial expressions in the excess over eight. -/
theorem high_bucket_readout (u : ℝ) (hu : 0 ≤ u) :
    signedEnvelope (8+u) = u^2+8*u+16 ∧
    adverse (8+u) = u+4 ∧ adverseSquare (8+u) = u^2+8*u+16 := by
  have h1 : (16:ℝ) ≤ (8+u-4)^2 := by nlinarith [sq_nonneg u]
  have h2 : (0:ℝ) ≤ 8+u-4 := by linarith
  simp only [signedEnvelope, adverseSquare, adverse, max_eq_right h1, max_eq_right h2]
  constructor
  · ring
  · constructor <;> ring

/-- Exact moment update on a high-score path, before weighting and summing.
No subtraction of nearly equal upper probability bounds is needed. -/
theorem high_bucket_update (w u delta : ℝ) :
    w*(u+delta) = w*u+delta*w ∧
    w*(u+delta)^2 = w*u^2+2*delta*(w*u)+delta^2*w := by
  constructor <;> ring

#print axioms actualExcessJoint_decode
#print axioms decode_le_upper
#print axioms source_score_comparison
#print axioms actual_signed_deficit_budgets
#print axioms high_bucket_readout

end
end Swarm.BBFM7.ExcessDecoder
