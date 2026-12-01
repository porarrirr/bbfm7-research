import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Finite two-scale survival domination on the literal conditional law.
The comparison variables are independent by construction of the comparison
operator, not an independence hypothesis on the actual binary path law. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TruncatedModerate
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss

noncomputable section

def survival (r s : ℝ) (h : ℕ) : ℝ := r^h * s^(h/2)

lemma pow_antitone_unit (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (i j : ℕ) (h : i ≤ j) : x^j ≤ x^i := by
  have hb : ∀ k : ℕ, x^k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hx).trans (by simpa using hx1)
  rw [show j = i+(j-i) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hx _) (hb _)

lemma survival_nonneg (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : ℕ) :
    0 ≤ survival r s h := by
  unfold survival
  positivity

lemma survival_antitone (r s : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : Antitone (survival r s) := by
  intro i j hij
  unfold survival
  exact mul_le_mul (pow_antitone_unit r hr hr1 i j hij)
    (pow_antitone_unit s hs hs1 (i/2) (j/2) (by omega))
    (pow_nonneg hs _) (pow_nonneg hr _)

/-- Outward cell bounds on the two ratios give all excess tails at once. -/
lemma multiRatio_two_le (z r s : ℝ) (hr : rho z ≤ r) (hs : rho (z^2) ≤ s)
    (h : ℕ) : multiRatio 2 z h ≤ survival r s h := by
  have hr0 := rho_nonneg z
  have hs0 := rho_nonneg (z^2)
  have h1 := pow_le_pow_left₀ hr0 hr h
  have h2 := pow_le_pow_left₀ hs0 hs (h/2)
  simpa [multiRatio, survival] using
    mul_le_mul h1 h2 (pow_nonneg hs0 _) (pow_nonneg (hr0.trans hr) _)

/-- A finite capped distribution, specified by its survival probabilities.
All mass above K is placed at K, not discarded and renormalized. -/
def capAvg (T : ℕ → ℝ) (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range K, (T i-T (i+1))*f i) + T K*f K

lemma capAvg_eq (T : ℕ → ℝ) (hT : T 0 = 1) (K : ℕ) (f : ℕ → ℝ) :
    capAvg T K f = f 0 + ∑ h ∈ range K, (f (h+1)-f h)*T (h+1) := by
  induction K with
  | zero => simp [capAvg, hT]
  | succ K ih =>
    have he : capAvg T (K+1) f =
        capAvg T K f + (f (K+1)-f K)*T (K+1) := by
      unfold capAvg
      rw [Finset.sum_range_succ]
      ring
    rw [he, ih, Finset.sum_range_succ]
    ring

lemma capAvg_mono (T : ℕ → ℝ) (hT : Antitone T)
    (hn : ∀ i, 0 ≤ T i) (K : ℕ) (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) :
    capAvg T K f ≤ capAvg T K g := by
  unfold capAvg
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr (hT (by omega)))
  · exact mul_le_mul_of_nonneg_left (h K) (hn K)

lemma payoff_expansion (f : ℕ → ℝ) (K i : ℕ) (hi : i ≤ K) :
    f i = f 0 + ∑ h ∈ range K,
      (f (h+1)-f h)*shifted (h+1) (fun _ => 1) i := by
  induction K generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    by_cases hik : i ≤ K
    · have hz : shifted (K+1) (fun _ => (1:ℝ)) i = 0 := by
        simp [shifted, show ¬ K+1 ≤ i by omega]
      rw [hz, mul_zero, add_zero]
      exact ih i hik
    · have he : i = K+1 := by omega
      subst i
      have hs : (∑ h ∈ range K, (f (h+1)-f h)*shifted (h+1) (fun _ => 1) (K+1)) =
          ∑ h ∈ range K, (f (h+1)-f h)*shifted (h+1) (fun _ => 1) K := by
        apply Finset.sum_congr rfl
        intro h hh
        have hh' := Finset.mem_range.mp hh
        simp [shifted, show h+1 ≤ K by omega, show h+1 ≤ K+1 by omega]
      have hone : shifted (K+1) (fun _ => (1:ℝ)) (K+1) = 1 := by simp [shifted]
      rw [hs, hone, mul_one]
      linarith only [ih K le_rfl]

/-- Tail summation for an arbitrary monotone test, with a finite capacity.
This is stronger than first and second moment bounds separately. -/
theorem weighted_payoff_le_cap (w f T : ℕ → ℝ) (n K : ℕ)
    (hn : n ≤ K+1) (hzero : ∀ i, n ≤ i → w i = 0)
    (hf : Monotone f) (hT : T 0 = 1)
    (htail : ∀ h, weighted (fun i => w (i+h)) (fun _ => 1) n ≤
      T h * weighted w (fun _ => 1) n) :
    weighted w f n ≤ capAvg T K f * weighted w (fun _ => 1) n := by
  let W := weighted w (fun _ => 1) n
  have he : weighted w f n = weighted w (fun i => f 0 +
      ∑ h ∈ range K, (f (h+1)-f h)*shifted (h+1) (fun _ => 1) i) n := by
    unfold weighted
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    exact payoff_expansion f K i (by have := Finset.mem_range.mp hi; omega)
  have hs : weighted w (fun i => ∑ h ∈ range K,
      (f (h+1)-f h)*shifted (h+1) (fun _ => 1) i) n =
      ∑ h ∈ range K, (f (h+1)-f h)*
        weighted (fun i => w (i+(h+1))) (fun _ => 1) n := by
    calc
      _ = ∑ i ∈ range n, ∑ h ∈ range K,
          w i*((f (h+1)-f h)*shifted (h+1) (fun _ => 1) i) := by
            simp only [weighted, Finset.mul_sum]
      _ = ∑ h ∈ range K, ∑ i ∈ range n,
          w i*((f (h+1)-f h)*shifted (h+1) (fun _ => 1) i) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← shift_test w n hzero (h+1) (fun _ => 1)]
        unfold weighted
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [he, weighted_add, weighted_const, hs, capAvg_eq T hT]
  change f 0*W + _ ≤ (f 0 + _)*W
  rw [add_mul, Finset.sum_mul]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro h _
  have hh := mul_le_mul_of_nonneg_left (htail (h+1))
    (sub_nonneg.mpr (hf (by omega : h ≤ h+1)))
  simpa only [W, mul_assoc] using hh

/-- Instantiation on the actual source block weights, without a new
hypothesis about the law. The outward envelope is a deterministic input. -/
theorem actual_excess_le_cap (m a K : ℕ) (ha : a ≤ m) (hK : a ≤ K)
    (z : ℝ) (hz : 0 < z) (T : ℕ → ℝ) (hT : T 0 = 1)
    (hRatio : ∀ h, multiRatio 2 z h ≤ T h) (f : ℕ → ℝ) (hf : Monotone f) :
    SmallTilt.excessAvg m a 0 z f ≤ capAvg T K f := by
  unfold SmallTilt.excessAvg
  apply (div_le_iff₀ (normalizer_pos m a 0 ha z hz.le)).2
  apply weighted_payoff_le_cap _ _ _ _ _ (by omega)
  · intro i hi
    simp [excessWeight, show ¬ i ≤ a by omega]
  · exact hf
  · exact hT
  · intro h
    have hb := actual_excess_multiscale_tail 1 m a 0 h ha z hz
    have hW := (normalizer_pos m a 0 ha z hz.le).le
    have hh := mul_le_mul_of_nonneg_right (hRatio h) hW
    have hb' : weighted (fun i => excessWeight m a 0 z (i+h))
        (fun _ => 1) (a-0+1) ≤ multiRatio 2 z h *
          weighted (excessWeight m a 0 z) (fun _ => 1) (a-0+1) := by
      simpa only [weighted, mul_one] using hb
    exact hb'.trans hh

/-- Survival envelope family, normalized and decreasing at each level. -/
def TailOK (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ i, T i 0 = 1 ∧ (∀ j, 0 ≤ T i j) ∧ Antitone (T i)

lemma tailOK_shift (T : ℕ → ℕ → ℝ) (hT : TailOK T) :
    TailOK (fun i => T (i+1)) := fun i => hT (i+1)

lemma survival_tailOK (r s : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    TailOK (fun i => survival (r i) (s i)) := by
  intro i
  exact ⟨by simp [survival], survival_nonneg _ _ (hr i).1 (hs i).1,
    survival_antitone _ _ (hr i).1 (hr i).2 (hs i).1 (hs i).2⟩

def lagPay : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → ℝ
  | 0, _, _ => 0
  | d+1, C, l => C 0*(l 0:ℝ) + lagPay d (fun i => C (i+1)) (fun i => l (i+1))

/-- A finite independent comparison, with the actual capacity bounded by U.
u is the current predecessor offset, x the accumulated reward. -/
def dom : ℕ → ℕ → (ℕ → ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → (ℝ → ℝ) → ℝ
  | 0, _, _, _, _, x, f => f x
  | d+1, U, T, C, u, x, f => capAvg (T 0) U (fun e =>
      dom d (U/2) (fun i => T (i+1)) (fun i => C (i+1))
        ((u+(e:ℝ)+1)/2) (x+C 0*(u+(e:ℝ))) f)

theorem dom_mono (d U : ℕ) (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (u v x y : ℝ) (f : ℝ → ℝ) (hT : TailOK T) (hC : ∀ i, 0 ≤ C i)
    (hu : u ≤ v) (hx : x ≤ y) (hf : Monotone f) :
    dom d U T C u x f ≤ dom d U T C v y f := by
  induction d generalizing U T C u v x y f with
  | zero => exact hf hx
  | succ d ih =>
    rw [dom, dom]
    apply capAvg_mono _ (hT 0).2.2 (hT 0).2.1
    intro e
    apply ih _ _ _ _ _ _ _ _ (tailOK_shift T hT) (fun i => hC (i+1))
    · linarith
    · exact add_le_add hx (mul_le_mul_of_nonneg_left (add_le_add_left hu _) (hC 0))
    · exact hf

/-- The actual predecessor offset is at most half the lag plus one half. -/
lemma child_offset (m l : ℕ) (hl : l ≤ m) :
    ((m/2-(m-l)/2 : ℕ):ℝ) ≤ ((l:ℝ)+1)/2 := by
  have hn : 2*(m/2-(m-l)/2) ≤ l+1 := by omega
  have h : (2:ℝ)*((m/2-(m-l)/2:ℕ):ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hn
  linarith

/-- Recursive comparison directly for jointExpect, with the floor carry
retained. No independence premise about the actual lags is present. -/
theorem joint_payoff_le_dom (d m a U : ℕ) (z : ℝ)
    (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ) (u x : ℝ) (f : ℝ → ℝ)
    (ha : a ≤ m) (hm : m ≤ U) (hz : 0 < z) (hu : ((m-a:ℕ):ℝ) ≤ u)
    (hT : TailOK T) (hC : ∀ i, 0 ≤ C i)
    (hRatio : ∀ i h, multiRatio 2 (levelTilt i z) h ≤ T i h)
    (hf : Monotone f) :
    jointExpect d m a 0 z (fun l => f (x+lagPay d C l)) ≤ dom d U T C u x f := by
  induction d generalizing m a U z T C u x f with
  | zero => simp [jointExpect, lagPay, dom]
  | succ d ih =>
    let Ts := fun i => T (i+1)
    let Cs := fun i => C (i+1)
    let g := fun e : ℕ => dom d (U/2) Ts Cs ((u+(e:ℝ)+1)/2)
      (x+C 0*(u+(e:ℝ))) f
    have hg : Monotone g := by
      intro i j hij
      have hij' : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
      apply dom_mono d (U/2) Ts Cs _ _ _ _ f (tailOK_shift T hT) (fun i => hC (i+1))
      · linarith
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hij' u) (hC 0)) x
      · exact hf
    have h1 : conditional m a 0 z (fun l =>
        jointExpect d (m/2) ((m-l)/2) 0 (z^2)
          (fun t => f ((x+C 0*(l:ℝ))+lagPay d Cs t))) ≤
        conditional m a 0 z (fun l => g (l-(m-a))) := by
      apply conditional_mono m a 0 ha z hz.le
      intro l hl
      have hnat : l ≤ (m-a)+(l-(m-a)) := by omega
      have hcast : (l:ℝ) ≤ ((m-a:ℕ):ℝ)+((l-(m-a):ℕ):ℝ) := by exact_mod_cast hnat
      have hl' : (l:ℝ) ≤ u+((l-(m-a):ℕ):ℝ) := by linarith
      have hchild : ((m/2-(m-l)/2:ℕ):ℝ) ≤
          (u+((l-(m-a):ℕ):ℝ)+1)/2 := by
        have h := child_offset m l hl
        linarith
      have hratio' : ∀ i h, multiRatio 2 (levelTilt i (z^2)) h ≤ Ts i h := by
        intro i h
        exact hRatio (i+1) h
      have hh := ih (m/2) ((m-l)/2) (U/2) (z^2) Ts Cs
        ((u+((l-(m-a):ℕ):ℝ)+1)/2) (x+C 0*(l:ℝ)) f
        (by omega) (by omega) (sq_pos_of_pos hz) hchild
        (tailOK_shift T hT) (fun i => hC (i+1)) hratio' hf
      apply hh.trans
      change _ ≤ dom d (U/2) Ts Cs ((u+((l-(m-a):ℕ):ℝ)+1)/2)
        (x+C 0*(u+((l-(m-a):ℕ):ℝ))) f
      exact dom_mono d (U/2) Ts Cs _ _ _ _ f (tailOK_shift T hT)
        (fun i => hC (i+1)) le_rfl
        (add_le_add_right (mul_le_mul_of_nonneg_left hl' (hC 0)) x) hf
    have he : conditional m a 0 z (fun l => g (l-(m-a))) =
        SmallTilt.excessAvg m a 0 z g := by
      unfold conditional SmallTilt.excessAvg
      simp
    have h2 := actual_excess_le_cap m a U ha (ha.trans hm) z hz (T 0)
      (hT 0).1 (fun h => hRatio 0 h) g hg
    rw [he] at h1
    have h := h1.trans h2
    simpa only [jointExpect, lagPay, consLag, ← add_assoc, dom, Cs, Ts, g] using h

/-- Actual root source, for arbitrary outward two-step ratio bounds. -/
theorem actual_root_payoff_le_dom (d m U : ℕ) (z : ℝ) (r s C : ℕ → ℝ)
    (f : ℝ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hratio : ∀ i, rho (levelTilt i z) ≤ r i)
    (hsratio : ∀ i, rho ((levelTilt i z)^2) ≤ s i)
    (hC : ∀ i, 0 ≤ C i) (hf : Monotone f) :
    jointExpect d m m 0 z (fun l => f (lagPay d C l)) ≤
      dom d U (fun i => survival (r i) (s i)) C 0 0 f := by
  have h := joint_payoff_le_dom d m m U z (fun i => survival (r i) (s i)) C
    0 0 f le_rfl hm hz (by simp) (survival_tailOK r s hr hs) hC
    (fun i h => multiRatio_two_le _ _ _ (hratio i) (hsratio i) h) hf
  simpa only [zero_add] using h

/-- Only positive deficit contributes to the signed mixed Taylor term. -/
lemma posPart_mono (S : ℝ) : Monotone (fun X : ℝ => max 0 (X-S)) := by
  intro x y h
  exact max_le_max le_rfl (sub_le_sub_right h S)

/-- For the square payment use an increasing test, not a false stochastic
ordering of the nonmonotone shifted square. -/
lemma shifted_sq_le_posPart (S X : ℝ) (hS : 0 ≤ S) (hX : 0 ≤ X) :
    (X-S)^2 ≤ S^2+(max 0 (X-S))^2 := by
  by_cases h : X ≤ S
  · rw [max_eq_left (sub_nonpos.mpr h)]
    nlinarith only [mul_nonneg hX (show 0 ≤ 2*S-X by linarith)]
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    linarith only [sq_nonneg S]

#print axioms actual_excess_le_cap
#print axioms actual_root_payoff_le_dom

end
end Swarm.BBFM7.TruncatedModerate
