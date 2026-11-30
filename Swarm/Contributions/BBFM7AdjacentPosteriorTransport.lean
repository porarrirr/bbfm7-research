import BBFM.Binary.LogConcavity.BinomialRefinementMLR

/-!
Adjacent-index transport for a binomial refinement.  Rather than compare
the two posterior distributions independently, couple them by moves of
size zero or one in the lower index.  This retains the cancellation in
the signed changes of the geometric/smoothing ratio.
-/

namespace BBFM.AdjacentPosterior
open Finset

noncomputable section

def prefix (f : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, f i

def tail (f : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ∑ i ∈ (range N).filter (fun i => ¬ i < k), f i

lemma prefix_succ (f : ℕ → ℝ) (k : ℕ) :
    prefix f (k+1) = prefix f k + f k := by
  simp only [prefix, sum_range_succ]

lemma prefix_tail (f : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    prefix f k + tail f N k = prefix f N := by
  have hf : (range N).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold prefix tail
  rw [← hf, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h : i < k <;> simp [h]

/-- Even a subprobability of total mass at most one is stochastically
dominated if the ordered likelihood-ratio inequality points downward. -/
theorem tail_le_of_cross (p q : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N)
    (hp : ∀ i, 0 ≤ p i) (hpt : prefix p N = 1)
    (hqt : prefix q N ≤ 1)
    (hcross : ∀ i j, i ≤ j → q j * p i ≤ q i * p j) :
    tail q N k ≤ tail p N k := by
  have hm : prefix p k * tail q N k ≤ prefix q k * tail p N k := by
    unfold prefix tail
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    have hi' := mem_range.mp hi
    have hj' := (mem_filter.mp hj).2
    simpa only [mul_comm] using hcross i j (by omega)
  have hA := prefix_tail p N k hk
  have hB := prefix_tail q N k hk
  have ht : 0 ≤ tail p N k := by
    unfold tail
    exact sum_nonneg (fun i _ => hp i)
  have hx : (prefix p k + tail p N k) * tail q N k ≤
      (prefix q k + tail q N k) * tail p N k := by
    nlinarith only [hm]
  rw [hA, hB, hpt, one_mul] at hx
  exact hx.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hqt ht)

lemma prefix_shift (f : ℕ → ℝ) (N : ℕ) :
    f 0 + prefix (fun i => f (i+1)) N = prefix f (N+1) := by
  induction N with
  | zero => simp [prefix]
  | succ n ih =>
    rw [prefix_succ (fun i => f (i+1)) n, prefix_succ f (n+1)]
    linarith only [ih]

/-- Two likelihood-ratio comparisons, one shifted, give CDF interlacing.
The shifted distribution is deliberately treated as a subprobability. -/
theorem interlacing (p q : ℕ → ℝ) (N u : ℕ) (hu : u ≤ N)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpt : prefix p N = 1) (hqt : prefix q N = 1) (hqN : q N = 0)
    (hf : ∀ i j, i ≤ j → p j * q i ≤ p i * q j)
    (hs : ∀ i j, i ≤ j → q (j+1) * p i ≤ q (i+1) * p j) :
    prefix q u ≤ prefix p u ∧ prefix p u ≤ prefix q (u+1) := by
  have hdown := tail_le_of_cross q p N u hu hq hqt hpt.le hf
  have hP := prefix_tail p N u hu
  have hQ := prefix_tail q N u hu
  have hshift := prefix_shift q N
  rw [prefix_succ q N, hqt, hqN, add_zero] at hshift
  have hst : prefix (fun i => q (i+1)) N ≤ 1 := by
    linarith only [hshift, hq 0]
  have hup := tail_le_of_cross p (fun i => q (i+1)) N u hu hp hpt hst hs
  have hS := prefix_tail (fun i => q (i+1)) N u hu
  have hSu := prefix_shift q u
  constructor <;> linarith only [hdown, hP, hQ, hpt, hqt, hshift, hup, hS, hSu]

def flow (p q : ℕ → ℝ) (u : ℕ) : ℝ := prefix p u - prefix q u

lemma flow_succ (p q : ℕ → ℝ) (u : ℕ) :
    flow p q (u+1) = flow p q u + p u - q u := by
  unfold flow
  rw [prefix_succ, prefix_succ]
  ring

theorem flow_bounds (p q : ℕ → ℝ) (u : ℕ)
    (h₀ : prefix q (u+1) ≤ prefix p (u+1))
    (h₁ : prefix p u ≤ prefix q (u+1)) :
    0 ≤ flow p q (u+1) ∧ flow p q (u+1) ≤ p u := by
  unfold flow
  rw [prefix_succ p u]
  constructor <;> linarith only [h₀, h₁, prefix_succ p u]

/-- Exact row/column mass balance, including the right boundary. -/
theorem transport_balance (p q g : ℕ → ℝ) (N : ℕ) :
    (∑ u ∈ range N,
      ((p u - flow p q (u+1))*g u + flow p q (u+1)*g (u+1))) =
    (∑ u ∈ range N, q u*g u) + flow p q N*g N := by
  induction N with
  | zero => simp [flow, prefix]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, flow_succ]
    ring

def posCharge (p q f g : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ u ∈ range N,
    ((p u-flow p q (u+1))*max 0 (g u-f u) +
      flow p q (u+1)*max 0 (g (u+1)-f u))

def negCharge (p q f g : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ u ∈ range N,
    ((p u-flow p q (u+1))*max 0 (f u-g u) +
      flow p q (u+1)*max 0 (f u-g (u+1)))

lemma max_sub_reverse (a b : ℝ) :
    max 0 (a-b) - max 0 (b-a) = a-b := by
  rcases le_total a b with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
    ring

theorem signed_charge_balance (p q f g : ℕ → ℝ) (N : ℕ)
    (hN : flow p q N = 0) :
    posCharge p q f g N - negCharge p q f g N =
      (∑ u ∈ range N, q u*g u) - (∑ u ∈ range N, p u*f u) := by
  unfold posCharge negCharge
  rw [← sum_sub_distrib]
  calc
    _ = ∑ u ∈ range N,
        ((p u-flow p q (u+1))*g u + flow p q (u+1)*g (u+1)-p u*f u) := by
      apply sum_congr rfl
      intro u hu
      calc
        _ = (p u-flow p q (u+1))*
              (max 0 (g u-f u)-max 0 (f u-g u)) +
            flow p q (u+1)*
              (max 0 (g (u+1)-f u)-max 0 (f u-g (u+1))) := by ring
        _ = _ := by rw [max_sub_reverse, max_sub_reverse]; ring
    _ = _ := by
      rw [sum_sub_distrib, transport_balance, hN, zero_mul, add_zero]

theorem charges_nonneg (p q f g : ℕ → ℝ) (N : ℕ)
    (h : ∀ u ∈ range N, 0 ≤ flow p q (u+1) ∧ flow p q (u+1) ≤ p u) :
    0 ≤ posCharge p q f g N ∧ 0 ≤ negCharge p q f g N := by
  constructor
  · unfold posCharge
    exact sum_nonneg (fun u hu => add_nonneg
      (mul_nonneg (sub_nonneg.mpr (h u hu).2) (le_max_left _ _))
      (mul_nonneg (h u hu).1 (le_max_left _ _)))
  · unfold negCharge
    exact sum_nonneg (fun u hu => add_nonneg
      (mul_nonneg (sub_nonneg.mpr (h u hu).2) (le_max_left _ _))
      (mul_nonneg (h u hu).1 (le_max_left _ _)))

/-- Using directional rather than absolute charges is essential: opposite
signs do not cost any curvature budget. -/
theorem signed_product (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a-b)*(c-d) ≤ max (a*c) (b*d) := by
  by_cases h₁ : 0 ≤ a-b
  · by_cases h₂ : 0 ≤ c-d
    · exact (mul_le_mul (by linarith only [hb] : a-b ≤ a)
        (by linarith only [hd] : c-d ≤ c) h₂ ha).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos h₁ (le_of_not_ge h₂)).trans
        ((mul_nonneg ha hc).trans (le_max_left _ _))
  · by_cases h₂ : 0 ≤ c-d
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h₁) h₂).trans
        ((mul_nonneg ha hc).trans (le_max_left _ _))
    · have hh : (b-a)*(d-c) ≤ b*d :=
        mul_le_mul (by linarith only [ha]) (by linarith only [hc])
          (by linarith only [le_of_not_ge h₂]) hb
      calc
        (a-b)*(c-d) = (b-a)*(d-c) := by ring
        _ ≤ max (a*c) (b*d) := hh.trans (le_max_right _ _)

open BinaryRefinementMLR

lemma kernel_nonneg (L k u : ℕ) : 0 ≤ kernel L k u := by
  unfold kernel
  split <;> positivity

def mass (f : ℕ → ℝ) (L k u : ℕ) : ℝ := f u * kernel L k u

def normalizer (f : ℕ → ℝ) (L k N : ℕ) : ℝ := prefix (mass f L k) N

def posterior (f : ℕ → ℝ) (L k N u : ℕ) : ℝ :=
  mass f L k u / normalizer f L k N

lemma posterior_total (f : ℕ → ℝ) (L k N : ℕ)
    (h : 0 < normalizer f L k N) :
    prefix (posterior f L k N) N = 1 := by
  unfold prefix posterior
  rw [← sum_div]
  change normalizer f L k N / normalizer f L k N = 1
  exact div_self h.ne'

lemma posterior_nonneg (f : ℕ → ℝ) (L k N u : ℕ)
    (hf : ∀ i, 0 ≤ f i) (h : 0 < normalizer f L k N) :
    0 ≤ posterior f L k N u :=
  div_nonneg (mul_nonneg (hf u) (kernel_nonneg L k u)) h.le

lemma shifted_kernel_minor (L k i j : ℕ) (hij : i ≤ j) :
    kernel L (k+1) (j+1) * kernel L k i ≤
      kernel L (k+1) (i+1) * kernel L k j := by
  simp only [kernel_eq_intBinomial]
  have h := intBinomial_adjacent_minor L ((k:ℤ)-2*j-1) ((k:ℤ)-2*i-1) (by omega)
  convert h using 1 <;> push_cast <;> ring_nf

/-- The input log-concavity is used only for the shifted comparison. The
unshifted one is simply the binomial TP2 minor. -/
theorem posterior_interlacing (f : ℕ → ℝ) (L k N u : ℕ) (hu : u ≤ N)
    (hf : ∀ i, 0 ≤ f i) (hN : f N = 0)
    (hLC : ∀ i j, i ≤ j → f (j+1)*f i ≤ f (i+1)*f j)
    (h₀ : 0 < normalizer f L k N)
    (h₁ : 0 < normalizer f L (k+1) N) :
    prefix (posterior f L (k+1) N) u ≤ prefix (posterior f L k N) u ∧
      prefix (posterior f L k N) u ≤ prefix (posterior f L (k+1) N) (u+1) := by
  apply interlacing _ _ N u hu
    (fun i => posterior_nonneg f L k N i hf h₀)
    (fun i => posterior_nonneg f L (k+1) N i hf h₁)
    (posterior_total f L k N h₀) (posterior_total f L (k+1) N h₁)
  · simp [posterior, mass, hN]
  · intro i j hij
    have hh := mul_le_mul_of_nonneg_left (kernel_adjacent_minor L k i j hij)
      (mul_nonneg (hf i) (hf j))
    have hh' : mass f L k j * mass f L (k+1) i ≤
        mass f L k i * mass f L (k+1) j := by
      unfold mass
      nlinarith only [hh]
    unfold posterior
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_le_div_of_nonneg_right hh' (mul_nonneg h₀.le h₁.le)
  · intro i j hij
    have hh := mul_le_mul (hLC i j hij) (shifted_kernel_minor L k i j hij)
      (mul_nonneg (kernel_nonneg L (k+1) (j+1)) (kernel_nonneg L k i))
      (mul_nonneg (hf (i+1)) (hf j))
    have hh' : mass f L (k+1) (j+1) * mass f L k i ≤
        mass f L (k+1) (i+1) * mass f L k j := by
      unfold mass
      nlinarith only [hh]
    unfold posterior
    rw [div_mul_div_comm, div_mul_div_comm]
    exact div_le_div_of_nonneg_right hh' (mul_nonneg h₁.le h₀.le)

theorem posterior_flow_bounds (f : ℕ → ℝ) (L k N u : ℕ) (hu : u < N)
    (hf : ∀ i, 0 ≤ f i) (hN : f N = 0)
    (hLC : ∀ i j, i ≤ j → f (j+1)*f i ≤ f (i+1)*f j)
    (h₀ : 0 < normalizer f L k N)
    (h₁ : 0 < normalizer f L (k+1) N) :
    0 ≤ flow (posterior f L k N) (posterior f L (k+1) N) (u+1) ∧
      flow (posterior f L k N) (posterior f L (k+1) N) (u+1) ≤
        posterior f L k N u := by
  exact flow_bounds _ _ u
    (posterior_interlacing f L k N (u+1) (by omega) hf hN hLC h₀ h₁).1
    (posterior_interlacing f L k N u (by omega) hf hN hLC h₀ h₁).2

/-- Dividing the geometric coefficient by the smoothing coefficient turns
the existing mixed-slope determinant into a product of consecutive
changes.  The signed transport budget is sufficient for that product. -/
theorem slope_of_ratio_budget (a b c d e f : ℝ)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : 2*(a/d-b/e)*(b/e-c/f) ≤ (b/e)^2*(e^2/(d*f)-1)) :
    2*(a*e-d*b)*(f*b-c*e) ≤ b^2*(e^2-d*f) := by
  have hl : (2*(a/d-b/e)*(b/e-c/f))*(d*f*e^2) =
      2*(a*e-d*b)*(f*b-c*e) := by
    field_simp [hd.ne', he.ne', hf.ne'] <;> ring
  have hr : ((b/e)^2*(e^2/(d*f)-1))*(d*f*e^2) =
      b^2*(e^2-d*f) := by
    field_simp [hd.ne', he.ne', hf.ne'] <;> ring
  have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ d*f*e^2)
  rwa [hl, hr] at hh

/-- Abstract closing step for three adjacent posterior rows. The actual
source task is to bound the two directional charges at every index. -/
theorem slope_of_signed_charges (a b c d e f P₀ N₀ P₁ N₁ : ℝ)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hP₀ : 0 ≤ P₀) (hN₀ : 0 ≤ N₀) (hP₁ : 0 ≤ P₁) (hN₁ : 0 ≤ N₁)
    (h₀ : b/e-a/d = P₀-N₀) (h₁ : c/f-b/e = P₁-N₁)
    (hbudget : 2*max (P₀*P₁) (N₀*N₁) ≤ (b/e)^2*(e^2/(d*f)-1)) :
    2*(a*e-d*b)*(f*b-c*e) ≤ b^2*(e^2-d*f) := by
  apply slope_of_ratio_budget a b c d e f hd he hf
  have hprod := signed_product P₀ N₀ P₁ N₁ hP₀ hN₀ hP₁ hN₁
  rw [← h₀, ← h₁] at hprod
  nlinarith only [hprod, hbudget]

/-- The joint numerator is allowed to be any finite nonnegative-source
field, provided it vanishes on zero posterior mass.  Its sum divided by
the normalizer is exactly the posterior expectation. -/
def localRatio (f g : ℕ → ℝ) (L k u : ℕ) : ℝ :=
  g u / mass f L k u

theorem ratio_expectation (f g : ℕ → ℝ) (L k N : ℕ)
    (h : 0 < normalizer f L k N)
    (hz : ∀ u ∈ range N, mass f L k u = 0 → g u = 0) :
    (∑ u ∈ range N, posterior f L k N u * localRatio f g L k u) =
      prefix g N / normalizer f L k N := by
  unfold prefix
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro u hu
  unfold posterior localRatio
  by_cases hm : mass f L k u = 0
  · simp [hm, hz u hu hm]
  · field_simp [hm, h.ne'] <;> ring

def stepPos (f g g' : ℕ → ℝ) (L k N : ℕ) : ℝ :=
  posCharge (posterior f L k N) (posterior f L (k+1) N)
    (localRatio f g L k) (localRatio f g' L (k+1)) N

def stepNeg (f g g' : ℕ → ℝ) (L k N : ℕ) : ℝ :=
  negCharge (posterior f L k N) (posterior f L (k+1) N)
    (localRatio f g L k) (localRatio f g' L (k+1)) N

theorem step_balance (f g g' : ℕ → ℝ) (L k N : ℕ)
    (hf : ∀ i, 0 ≤ f i) (hN : f N = 0)
    (hLC : ∀ i j, i ≤ j → f (j+1)*f i ≤ f (i+1)*f j)
    (h₀ : 0 < normalizer f L k N)
    (h₁ : 0 < normalizer f L (k+1) N)
    (hz₀ : ∀ u ∈ range N, mass f L k u = 0 → g u = 0)
    (hz₁ : ∀ u ∈ range N, mass f L (k+1) u = 0 → g' u = 0) :
    0 ≤ stepPos f g g' L k N ∧ 0 ≤ stepNeg f g g' L k N ∧
      prefix g' N / normalizer f L (k+1) N -
        prefix g N / normalizer f L k N =
        stepPos f g g' L k N - stepNeg f g g' L k N := by
  have hb := charges_nonneg (posterior f L k N) (posterior f L (k+1) N)
    (localRatio f g L k) (localRatio f g' L (k+1)) N
    (fun u hu => posterior_flow_bounds f L k N u (mem_range.mp hu) hf hN hLC h₀ h₁)
  have he : flow (posterior f L k N) (posterior f L (k+1) N) N = 0 := by
    unfold flow
    rw [posterior_total f L k N h₀, posterior_total f L (k+1) N h₁]
    ring
  have hs := signed_charge_balance (posterior f L k N) (posterior f L (k+1) N)
    (localRatio f g L k) (localRatio f g' L (k+1)) N he
  rw [ratio_expectation f g' L (k+1) N h₁ hz₁,
      ratio_expectation f g L k N h₀ hz₀] at hs
  exact ⟨hb.1, hb.2, hs.symm⟩

/-- The full generic posterior-to-mixed-slope implication. The three
numerator fields must be the actual source fields in an application. -/
theorem posterior_mixed_slope (f g₀ g₁ g₂ : ℕ → ℝ) (L k N : ℕ)
    (hf : ∀ i, 0 ≤ f i) (hN : f N = 0)
    (hLC : ∀ i j, i ≤ j → f (j+1)*f i ≤ f (i+1)*f j)
    (h₀ : 0 < normalizer f L k N)
    (h₁ : 0 < normalizer f L (k+1) N)
    (h₂ : 0 < normalizer f L (k+1+1) N)
    (hz₀ : ∀ u ∈ range N, mass f L k u = 0 → g₀ u = 0)
    (hz₁ : ∀ u ∈ range N, mass f L (k+1) u = 0 → g₁ u = 0)
    (hz₂ : ∀ u ∈ range N, mass f L (k+1+1) u = 0 → g₂ u = 0)
    (hbudget :
      2*max (stepPos f g₀ g₁ L k N * stepPos f g₁ g₂ L (k+1) N)
        (stepNeg f g₀ g₁ L k N * stepNeg f g₁ g₂ L (k+1) N) ≤
        (prefix g₁ N / normalizer f L (k+1) N)^2 *
          (normalizer f L (k+1) N^2 /
            (normalizer f L k N * normalizer f L (k+1+1) N)-1)) :
    2*(prefix g₀ N * normalizer f L (k+1) N -
          normalizer f L k N * prefix g₁ N) *
      (normalizer f L (k+1+1) N * prefix g₁ N -
          prefix g₂ N * normalizer f L (k+1) N) ≤
      (prefix g₁ N)^2 *
        ((normalizer f L (k+1) N)^2 -
          normalizer f L k N * normalizer f L (k+1+1) N) := by
  obtain ⟨hP₀,hM₀,hD₀⟩ := step_balance f g₀ g₁ L k N hf hN hLC h₀ h₁ hz₀ hz₁
  obtain ⟨hP₁,hM₁,hD₁⟩ := step_balance f g₁ g₂ L (k+1) N hf hN hLC h₁ h₂ hz₁ hz₂
  exact slope_of_signed_charges _ _ _ _ _ _ _ _ _ _ h₀ h₁ h₂
    hP₀ hM₀ hP₁ hM₁ hD₀ hD₁ hbudget

end
#print axioms posterior_mixed_slope
#print axioms posterior_flow_bounds
#print axioms signed_charge_balance
#print axioms slope_of_signed_charges
end BBFM.AdjacentPosterior
