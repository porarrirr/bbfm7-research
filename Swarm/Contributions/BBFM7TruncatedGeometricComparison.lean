import Swarm.Contributions.BBFM7ActualGaussianIntegral

/-! Exact finite truncated-geometric comparison for the literal source
conditional law. Compare the excesses, not independent actual lags.
The comparator keeps its finite normalizer rather than putting all
remaining geometric tail mass at the capacity endpoint. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.SourcePathKernel.JointMoments.TruncatedComparison
open AggregateLoss
open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath

noncomputable section

/-- A likelihood-ratio ordering implies an ordering for every increasing
payoff, by symmetrizing the two finite sums. -/
theorem weighted_lr_compare (n : ℕ) (a b f : ℕ → ℝ)
    (hc : ∀ i j, i ≤ j → a j * b i ≤ a i * b j)
    (hf : Monotone f) :
    weighted a f n * weighted b (fun _ => 1) n ≤
      weighted b f n * weighted a (fun _ => 1) n := by
  let T := fun i j : ℕ => (a i * f i) * b j - a i * (b j * f j)
  have hp (i j : ℕ) : T i j + T j i ≤ 0 := by
    have he : T i j + T j i =
        (a i * b j - a j * b i) * (f i - f j) := by
      dsimp [T]
      ring
    rw [he]
    rcases le_total i j with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hc i j h))
        (sub_nonpos.mpr (hf h))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc j i h))
        (sub_nonneg.mpr (hf h))
  have hs : (∑ i ∈ range n, ∑ j ∈ range n, (T i j + T j i)) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => hp i j))
  have hswap : (∑ i ∈ range n, ∑ j ∈ range n, T j i) =
      ∑ i ∈ range n, ∑ j ∈ range n, T i j := by
    exact Finset.sum_comm
  have hT : (∑ i ∈ range n, ∑ j ∈ range n, T i j) =
      (∑ i ∈ range n, a i * f i) * (∑ i ∈ range n, b i) -
      (∑ i ∈ range n, b i * f i) * (∑ i ∈ range n, a i) := by
    dsimp [T]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp only [Finset.sum_add_distrib] at hs
  rw [hswap, hT] at hs
  unfold weighted
  simp only [mul_one]
  linarith only [hs]

lemma step_iterate (w : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, w (i+1) ≤ r*w i) (i k : ℕ) :
    w (i+k) ≤ r^k*w i := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ r*w (i+k) := by simpa only [Nat.add_assoc] using h (i+k)
      _ ≤ r*(r^k*w i) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ]; ring

lemma step_lr (w : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, w (i+1) ≤ r*w i) (i j : ℕ) (hij : i ≤ j) :
    w j*r^i ≤ w i*r^j := by
  have hp : r^(j-i)*r^i = r^j := by
    rw [← pow_add, Nat.sub_add_cancel hij]
  have hs : w j ≤ r^(j-i)*w i := by
    simpa only [Nat.add_sub_of_le hij] using step_iterate w r hr h i (j-i)
  calc
    _ ≤ (r^(j-i)*w i)*r^i := mul_le_mul_of_nonneg_right hs (pow_nonneg hr i)
    _ = w i*(r^(j-i)*r^i) := by ring
    _ = _ := by rw [hp]

lemma weighted_pad (w f : ℕ → ℝ) (n K : ℕ) (hn : n ≤ K)
    (hz : ∀ i, n ≤ i → w i = 0) :
    weighted w f K = weighted w f n := by
  unfold weighted
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hn)
  intro i _ hi
  have hi' : n ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  simp only [hz i hi', zero_mul]

def geomExpect (r : ℝ) (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  weighted (fun i => r^i) f (K+1) /
    weighted (fun i => r^i) (fun _ => 1) (K+1)

lemma geom_normalizer_pos (r : ℝ) (K : ℕ) (hr : 0 ≤ r) :
    0 < weighted (fun i => r^i) (fun _ => 1) (K+1) := by
  unfold weighted
  have h : r^0*1 ≤ ∑ i ∈ range (K+1), r^i*1 :=
    Finset.single_le_sum (f := fun i => r^i*1)
      (fun i _ => mul_nonneg (pow_nonneg hr i) (by norm_num))
      (Finset.mem_range.mpr (Nat.zero_lt_succ K))
  norm_num at h
  simpa only [mul_one] using (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) h)

lemma geom_mono (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (f g : ℕ → ℝ)
    (h : ∀ i, f i ≤ g i) :
    geomExpect r K f ≤ geomExpect r K g := by
  unfold geomExpect
  apply div_le_div_of_nonneg_right _ (geom_normalizer_pos r K hr).le
  unfold weighted
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (pow_nonneg hr i))

/-- Source-specific conditional domination. The capacity K is an upper
bound on the actual conditional excess support, and R bounds its
actual block ratio. Arbitrary increasing payoffs are permitted. -/
theorem actual_conditional_excess_le (m a b K : ℕ) (z R : ℝ)
    (ha : a ≤ m) (hz : 0 < z) (hK : a-b ≤ K) (hR : rho z ≤ R)
    (f : ℕ → ℝ) (hf : Monotone f) :
    conditional m a b z (fun l => f (l-(m-a))) ≤ geomExpect R K f := by
  let w := excessWeight m a b z
  have hR0 : 0 ≤ R := (rho_nonneg z).trans hR
  have hstep (i : ℕ) : w (i+1) ≤ R*w i :=
    (excessWeight_step m a b ha z hz i).trans
      (mul_le_mul_of_nonneg_right hR (excessWeight_nonneg m a b z hz.le i))
  have hzero (i : ℕ) (hi : a-b+1 ≤ i) : w i = 0 := by
    simp [w, excessWeight, show ¬ i ≤ a-b by omega]
  have hc := weighted_lr_compare (K+1) w (fun i => R^i) f
    (fun i j hij => step_lr w R hR0 hstep i j hij) hf
  rw [weighted_pad w f (a-b+1) (K+1) (by omega) hzero,
    weighted_pad w (fun _ => 1) (a-b+1) (K+1) (by omega) hzero] at hc
  have ha' : 0 < weighted w (fun _ => 1) (a-b+1) :=
    normalizer_pos m a b ha z hz.le
  have h := (div_le_div_iff₀ ha' (geom_normalizer_pos R K hR0)).2 hc
  unfold conditional geomExpect
  simpa only [Nat.add_sub_cancel_left] using h

/-- The independent comparison product is defined by nested finite
normalized geometric sums. There is no claim of independence of
coordinates of the source law. -/
def geomJoint : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, _, f => f (fun _ => 0)
  | d+1, r, K, f =>
      geomExpect (r 0) (K 0) (fun e =>
        geomJoint d (fun i => r (i+1)) (fun i => K (i+1))
          (fun t => f (consLag e t)))

lemma geomJoint_mono (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i) (f g : (ℕ → ℕ) → ℝ)
    (h : ∀ l, f l ≤ g l) :
    geomJoint d r K f ≤ geomJoint d r K g := by
  induction d generalizing r K f g with
  | zero => exact h _
  | succ d ih =>
    simp only [geomJoint]
    apply geom_mono _ _ (hr 0)
    intro e
    exact ih _ _ (fun i => hr (i+1)) _ _ (fun t => h (consLag e t))

def CoordMono (f : (ℕ → ℕ) → ℝ) : Prop :=
  ∀ l l', (∀ i, l i ≤ l' i) → f l ≤ f l'

lemma cons_mono {e e' : ℕ} {l l' : ℕ → ℕ}
    (he : e ≤ e') (hl : ∀ i, l i ≤ l' i) :
    ∀ i, consLag e l i ≤ consLag e' l' i := by
  intro i
  cases i with
  | zero => exact he
  | succ i => exact hl i

/-- Same actual transitions as jointExpect, with each lag reported as
the excess above the current smallest feasible lag. -/
def actualExcessJoint : ℕ → ℕ → ℕ → ℝ → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, _, _, f => f (fun _ => 0)
  | d+1, m, a, z, f =>
      conditional m a 0 z (fun l =>
        actualExcessJoint d (m/2) ((m-l)/2) (z^2)
          (fun t => f (consLag (l-(m-a)) t)))

def excessOf : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | m, a, l, 0 => l 0-(m-a)
  | m, _, l, i+1 => excessOf (m/2) ((m-l 0)/2) (fun j => l (j+1)) i

lemma excessOf_zero (m a : ℕ) :
    excessOf m a (fun _ => 0) = (fun _ => 0) := by
  funext i
  induction i generalizing m a with
  | zero => simp [excessOf]
  | succ i ih =>
    simp only [excessOf]
    exact ih _ _

/-- Exact identification with the already verified actual joint law. -/
theorem actualExcessJoint_eq (d m a : ℕ) (z : ℝ) (f : (ℕ → ℕ) → ℝ) :
    actualExcessJoint d m a z f =
      jointExpect d m a 0 z (fun l => f (excessOf m a l)) := by
  induction d generalizing m a z f with
  | zero => simp [actualExcessJoint, jointExpect, excessOf_zero]
  | succ d ih =>
    simp only [actualExcessJoint, jointExpect]
    apply congrArg (conditional m a 0 z)
    funext l
    rw [ih]
    apply congrArg (jointExpect d (m/2) ((m-l)/2) 0 (z^2))
    funext t
    apply congrArg f
    funext i
    cases i <;> rfl

/-- All actual conditional excesses can be compared simultaneously to
one independent product of finite truncated geometrics. This is an
ordering of monotone payoffs, not a coupling assumption on the source. -/
theorem actual_excess_product_le (d m a : ℕ) (z : ℝ)
    (r : ℕ → ℝ) (K : ℕ → ℕ) (ha : a ≤ m) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ r i)
    (hK : ∀ i < d, levelRow i m ≤ K i)
    (hR : ∀ i < d, rho (levelTilt i z) ≤ r i)
    (f : (ℕ → ℕ) → ℝ) (hf : CoordMono f) :
    actualExcessJoint d m a z f ≤ geomJoint d r K f := by
  induction d generalizing m a z r K f with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [actualExcessJoint, geomJoint]
    let G : ℕ → ℝ := fun e =>
      geomJoint d (fun i => r (i+1)) (fun i => K (i+1))
        (fun t => f (consLag e t))
    have hG : Monotone G := by
      intro e e' he
      apply geomJoint_mono _ _ _ (fun i => hr (i+1))
      intro t
      exact hf _ _ (cons_mono he (fun _ => le_rfl))
    have hs := conditional_mono m a 0 ha z hz.le
      (fun l => actualExcessJoint d (m/2) ((m-l)/2) (z^2)
        (fun t => f (consLag (l-(m-a)) t)))
      (fun l => G (l-(m-a))) (by
        intro l hl
        apply ih (m/2) ((m-l)/2) (z^2) (fun i => r (i+1))
          (fun i => K (i+1)) (by omega) (sq_pos_of_pos hz)
          (fun i => hr (i+1))
        · intro i hi
          exact hK (i+1) (by omega)
        · intro i hi
          exact hR (i+1) (by omega)
        · intro t t' ht
          exact hf _ _ (cons_mono le_rfl ht))
    have hcap : a-0 ≤ K 0 := by
      have hh : m ≤ K 0 := hK 0 (Nat.zero_lt_succ d)
      omega
    have hratio : rho z ≤ r 0 := hR 0 (Nat.zero_lt_succ d)
    exact hs.trans (actual_conditional_excess_le m a 0 (K 0) z (r 0)
      ha hz hcap hratio G hG)

/-- Actual normalized source law, without an extra probabilistic model. -/
theorem literal_joint_excess_product_le (d m : ℕ) (z : ℝ)
    (r : ℕ → ℝ) (K : ℕ → ℕ) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ r i)
    (hK : ∀ i < d, levelRow i m ≤ K i)
    (hR : ∀ i < d, rho (levelTilt i z) ≤ r i)
    (f : (ℕ → ℕ) → ℝ) (hf : CoordMono f) :
    jointExpect d m m 0 z (fun l => f (excessOf m m l)) ≤
      geomJoint d r K f := by
  rw [← actualExcessJoint_eq]
  exact actual_excess_product_le d m m z r K le_rfl hz hr hK hR f hf

/-- On fine scales the literal minimum of the two possible group
variances equals the original reference contribution. Thus a missing
fine scale must not be charged against a coarse-only reserve ratio. -/
theorem fine_group_no_loss (x : ℝ) (hx : 1/2 ≤ x) (hx1 : x ≤ 1) :
    min (2*variance (probability x)) (4*variance (probability (x^2))) =
      2*variance (probability x) := by
  have h0 : 0 ≤ x := by linarith
  have hv (y : ℝ) (hy : 0 ≤ y) :
      variance (probability y) = y/(1+y)^2 := by
    unfold variance probability
    field_simp [show 1+y ≠ 0 by positivity]
    ring
  rw [hv x h0, hv (x^2) (sq_nonneg x)]
  apply min_eq_left
  rw [show 2*(x/(1+x)^2) = (2*x)/(1+x)^2 by ring,
    show 4*(x^2/(1+x^2)^2) = (4*x^2)/(1+x^2)^2 by ring]
  apply (div_le_div_iff₀ (by positivity : 0 < (1+x)^2)
    (by positivity : 0 < (1+x^2)^2)).2
  have h4 : x^4 ≤ x^3 := by
    nlinarith only [mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr hx1)]
  have hp : (1+x^2)^2 ≤ 2*x*(1+x)^2 := by
    nlinarith only [hx, h4, sq_nonneg x, pow_nonneg h0 3]
  nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*x by positivity)]

#print axioms actual_conditional_excess_le
#print axioms literal_joint_excess_product_le
#print axioms fine_group_no_loss

end
end Swarm.BBFM7.SourcePathKernel.JointMoments.TruncatedComparison
