import Swarm.Contributions.BBFM7OuterDependentMoments

/-! All-scale survival comparison for the literal source. The finite
payoff transport adapts the two-scale proof candidate of #455 and
repairs its observed first-module diagnostics. No import of #455. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.MultiBitMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
noncomputable section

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
    change w i * f i = w i * (f 0 + ∑ h ∈ range K,
      (f (h+1)-f h)*shifted (h+1) (fun _ => 1) i)
    exact congrArg (fun x : ℝ => w i*x)
      (payoff_expansion f K i (by have := Finset.mem_range.mp hi; omega))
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
theorem actual_excess_le_cap (m a K D : ℕ) (ha : a ≤ m) (hK : a ≤ K)
    (z : ℝ) (hz : 0 < z) (T : ℕ → ℝ) (hT : T 0 = 1)
    (hRatio : ∀ h, multiRatio (D+1) z h ≤ T h) (f : ℕ → ℝ) (hf : Monotone f) :
    SmallTilt.excessAvg m a 0 z f ≤ capAvg T K f := by
  unfold SmallTilt.excessAvg
  apply (div_le_iff₀ (normalizer_pos m a 0 ha z hz.le)).2
  apply weighted_payoff_le_cap _ _ _ _ _ (by omega)
  · intro i hi
    rw [excessWeight, ite_eq_right (show ¬ i ≤ a-0 by omega)]
  · exact hf
  · exact hT
  · intro h
    have hb := actual_excess_multiscale_tail D m a 0 h ha z hz
    have hW := (normalizer_pos m a 0 ha z hz.le).le
    have hh := mul_le_mul_of_nonneg_right (hRatio h) hW
    have hb' : weighted (fun i => excessWeight m a 0 z (i+h))
        (fun _ => 1) (a-0+1) ≤ multiRatio (D+1) z h *
          weighted (excessWeight m a 0 z) (fun _ => 1) (a-0+1) := by
      simpa only [weighted, mul_one] using hb
    exact hb'.trans hh

/-- Survival envelope family, normalized and decreasing at each level. -/
def TailOK (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ i, T i 0 = 1 ∧ (∀ j, 0 ≤ T i j) ∧ Antitone (T i)

lemma tailOK_shift (T : ℕ → ℕ → ℝ) (hT : TailOK T) :
    TailOK (fun i => T (i+1)) := fun i => hT (i+1)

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
    · exact add_le_add hx (mul_le_mul_of_nonneg_left (show u+(e:ℝ) ≤ v+(e:ℝ) by linarith) (hC 0))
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
    (D : ℕ → ℕ) (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ) (u x : ℝ) (f : ℝ → ℝ)
    (ha : a ≤ m) (hm : m ≤ U) (hz : 0 < z) (hu : ((m-a:ℕ):ℝ) ≤ u)
    (hT : TailOK T) (hC : ∀ i, 0 ≤ C i)
    (hRatio : ∀ i h, multiRatio (D i+1) (levelTilt i z) h ≤ T i h)
    (hf : Monotone f) :
    jointExpect d m a 0 z (fun l => f (x+lagPay d C l)) ≤ dom d U T C u x f := by
  induction d generalizing m a U z D T C u x f with
  | zero => simp [jointExpect, lagPay, dom]
  | succ d ih =>
    let Ds := fun i => D (i+1)
    let Ts := fun i => T (i+1)
    let Cs := fun i => C (i+1)
    let g := fun e : ℕ => dom d (U/2) Ts Cs ((u+(e:ℝ)+1)/2)
      (x+C 0*(u+(e:ℝ))) f
    have hg : Monotone g := by
      intro i j hij
      have hij' : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
      apply dom_mono d (U/2) Ts Cs _ _ _ _ f (tailOK_shift T hT) (fun i => hC (i+1))
      · linarith
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (show u+(i:ℝ) ≤ u+(j:ℝ) by linarith) (hC 0))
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
      have hratio' : ∀ i h, multiRatio (Ds i+1) (levelTilt i (z^2)) h ≤ Ts i h := by
        intro i h
        exact hRatio (i+1) h
      have hh := ih (m/2) ((m-l)/2) (U/2) (z^2) Ds Ts Cs
        ((u+((l-(m-a):ℕ):ℝ)+1)/2) (x+C 0*(l:ℝ)) f
        (by omega) (by omega) (sq_pos_of_pos hz) hchild
        (tailOK_shift T hT) (fun i => hC (i+1)) hratio' hf
      apply hh.trans
      change _ ≤ dom d (U/2) Ts Cs ((u+((l-(m-a):ℕ):ℝ)+1)/2)
        (x+C 0*(u+((l-(m-a):ℕ):ℝ))) f
      exact dom_mono d (U/2) Ts Cs _ _ _ _ f (tailOK_shift T hT)
        (fun i => hC (i+1)) le_rfl
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl' (hC 0))) hf
    have he : conditional m a 0 z (fun l => g (l-(m-a))) =
        SmallTilt.excessAvg m a 0 z g := by
      unfold conditional SmallTilt.excessAvg
      simp
    have h2 := actual_excess_le_cap m a U (D 0) ha (ha.trans hm) z hz (T 0)
      (hT 0).1 (fun h => hRatio 0 h) g hg
    rw [he] at h1
    have h := h1.trans h2
    simpa only [jointExpect, lagPay, consLag, ← add_assoc, dom, Cs, Ts, g] using h


/-- Exact dyadic survival, with each coefficient supplied by a deterministic
upper bound on the corresponding actual ratio. -/
def surv : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, _ => 1
  | d+1, r, h => r 0 ^ h * surv d (fun j => r (j+1)) (h/2)

lemma surv_zero (d : ℕ) (r : ℕ → ℝ) : surv d r 0 = 1 := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih => simp [surv, ih]

lemma surv_nonneg (d : ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ℕ) : 0 ≤ surv d r h := by
  induction d generalizing r h with
  | zero => simp [surv]
  | succ d ih =>
    exact mul_nonneg (pow_nonneg (hr 0) _) (ih _ (fun i => hr (i+1)) _)

lemma surv_antitone (d : ℕ) (r : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) : Antitone (surv d r) := by
  induction d generalizing r with
  | zero => intro i j hij; simp [surv]
  | succ d ih =>
    intro i j hij
    simp only [surv]
    exact mul_le_mul (pow_antitone_unit _ (hr 0).1 (hr 0).2 _ _ hij)
      (ih _ (fun k => hr (k+1)) (show i/2 ≤ j/2 by omega))
      (surv_nonneg d _ (fun k => (hr (k+1)).1) _)
      (pow_nonneg (hr 0).1 _)

theorem multiRatio_le_surv (d : ℕ) (z : ℝ) (r : ℕ → ℝ)
    (hr : ∀ i, rho (levelTilt i z) ≤ r i) (h : ℕ) :
    multiRatio d z h ≤ surv d r h := by
  induction d generalizing z r h with
  | zero => simp [multiRatio, surv]
  | succ d ih =>
    have h0 : rho z ≤ r 0 := hr 0
    have h1 : ∀ i, rho (levelTilt i (z^2)) ≤ r (i+1) := fun i => hr (i+1)
    simp only [multiRatio, surv]
    exact mul_le_mul (pow_le_pow_left₀ (rho_nonneg z) h0 _)
      (ih _ _ h1 _) (multiRatio_nonnegative d _ _) (pow_nonneg ((rho_nonneg z).trans h0) _)

/-- Source comparison uses an independently chosen finite depth at each
stage, not an independent replacement of the actual lag variables. -/
theorem actual_root_payoff_le_dom (d m U : ℕ) (z : ℝ)
    (D : ℕ → ℕ) (r : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (f : ℝ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1)
    (hratio : ∀ i j, rho (levelTilt j (levelTilt i z)) ≤ r i j)
    (hC : ∀ i, 0 ≤ C i) (hf : Monotone f) :
    jointExpect d m m 0 z (fun l => f (lagPay d C l)) ≤
      dom d U (fun i => surv (D i+1) (r i)) C 0 0 f := by
  let T := fun i => surv (D i+1) (r i)
  have hT : TailOK T := fun i =>
    ⟨surv_zero _ _, surv_nonneg _ _ (fun j => (hr i j).1),
      surv_antitone _ _ (hr i)⟩
  have hR : ∀ i h, multiRatio (D i+1) (levelTilt i z) h ≤ T i h :=
    fun i h => multiRatio_le_surv _ _ _ (hratio i) h
  have h := joint_payoff_le_dom d m m U z D T C 0 0 f le_rfl hm hz
    (by simp) hT hC hR hf
  simpa only [zero_add, T] using h

end
#print axioms actual_excess_le_cap
#print axioms actual_root_payoff_le_dom
end Swarm.BBFM7.MultiBitMoments
