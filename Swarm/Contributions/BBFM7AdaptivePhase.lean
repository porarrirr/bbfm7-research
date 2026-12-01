import Swarm.Contributions.BBFM7LiteralDyadicPaths
import Mathlib.Tactic

/-!
# Adaptive finite stochastic comparison for the literal path law

The comparison uses finite summation by parts, not a continuous coupling.
The tilted root cutoff and all later cutoffs are included. The reference
law is the product of capped geometric laws, with an affine lag update.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.AdaptivePhase
open Swarm.BBFM7.LiteralDyadicPaths

noncomputable section

private theorem prefix_if_sum (g : ℕ → ℝ) (n t : ℕ) :
    (∑ j ∈ range n, if j < t then g j else 0) =
      ∑ j ∈ range (min n t), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n < t
    · rw [ite_eq_left h, min_eq_left (by omega : n ≤ t),
        min_eq_left (by omega : n+1 ≤ t), sum_range_succ]
    · rw [ite_eq_right h, min_eq_right (by omega : t ≤ n),
        min_eq_right (by omega : t ≤ n+1), add_zero]

private theorem sum_delta (f : ℕ → ℝ) (n : ℕ) :
    f 0 + (∑ h ∈ range n, (f (h+1)-f h)) = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih]

/-- Exact finite summation by parts in reversed (excess-lag) order. -/
theorem prefix_payoff_identity (w f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), w j * f (n-j)) =
      (∑ j ∈ range (n+1), w j)*f 0 +
      ∑ h ∈ range n, (∑ j ∈ range (n-h), w j)*(f (h+1)-f h) := by
  calc
    _ = ∑ j ∈ range (n+1), w j *
        (f 0 + ∑ h ∈ range n, if h < n-j then f (h+1)-f h else 0) := by
      apply sum_congr rfl
      intro j _
      rw [prefix_if_sum, min_eq_right (Nat.sub_le n j), sum_delta]
    _ = (∑ j ∈ range (n+1), w j)*f 0 +
        ∑ j ∈ range (n+1), ∑ h ∈ range n,
          (if j < n-h then w j else 0)*(f (h+1)-f h) := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [mul_add, mul_sum]
      congr 1
      apply sum_congr rfl
      intro h _
      by_cases hh : h < n-j
      · have hj : j < n-h := by omega
        simp [hh, hj]
      · have hj : ¬ j < n-h := by omega
        simp [hh, hj]
    _ = _ := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [← sum_mul, prefix_if_sum,
        min_eq_right (by omega : n-h ≤ n+1)]

/-- Expectation under the genuine capped geometric probability law.
At rho=1 it is exactly the deterministic cap. -/
def geoPay (ρ : ℝ) (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ e ∈ range K, (1-ρ)*ρ^e*f e) + ρ^K*f K

theorem geoPay_tail (ρ : ℝ) (K : ℕ) (f : ℕ → ℝ) :
    geoPay ρ K f = f 0 + ∑ h ∈ range K, ρ^(h+1)*(f (h+1)-f h) := by
  induction K with
  | zero => simp [geoPay]
  | succ K ih =>
    calc
      _ = geoPay ρ K f + ρ^(K+1)*(f (K+1)-f K) := by
        simp only [geoPay, sum_range_succ, pow_succ]
        ring
      _ = _ := by rw [ih, sum_range_succ]; ring

theorem geoPay_const (ρ : ℝ) (K : ℕ) (x : ℝ) :
    geoPay ρ K (fun _ => x) = x := by
  rw [geoPay_tail]
  simp

theorem geoPay_mono (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (K : ℕ) (f g : ℕ → ℝ) (h : ∀ e, f e ≤ g e) :
    geoPay ρ K f ≤ geoPay ρ K g := by
  unfold geoPay
  apply add_le_add
  · apply sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_left (h e)
      (mul_nonneg (sub_nonneg.mpr hρ') (pow_nonneg hρ e))
  · exact mul_le_mul_of_nonneg_left (h K) (pow_nonneg hρ K)

theorem geoPay_cap_mono (ρ : ℝ) (hρ : 0 ≤ ρ)
    (n K : ℕ) (hK : n ≤ K) (f : ℕ → ℝ) (hf : Monotone f) :
    geoPay ρ n f ≤ geoPay ρ K f := by
  rw [geoPay_tail, geoPay_tail]
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg (range_mono hK)
    (fun h _ _ => mul_nonneg (pow_nonneg hρ _) (sub_nonneg.mpr (hf (by omega))))

/-- The actual finite completion law is dominated by a capped geometric
law for EVERY increasing payoff, without any assumption about
independence of successive actual lags. Also handles r>1 by rho=1. -/
theorem layer_compare (r ρ : ℝ) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hdom : r ≤ ρ ∨ ρ = 1) (next : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ next j) (hm : Monotone next)
    (m lo a K : ℕ) (ha : a ≤ m) (hlo : lo ≤ a) (hK : a-lo ≤ K)
    (f : ℕ → ℝ) (hf : Monotone f) :
    (∑ j ∈ range (a+1-lo),
        r^(m-(lo+j))*next ((lo+j)/2)*f (a-(lo+j))) ≤
      layerMass r next m lo a * geoPay ρ K f := by
  let n := a-lo
  let w : ℕ → ℝ := fun j => r^(m-(lo+j))*next ((lo+j)/2)
  have hw : ∀ j, 0 ≤ w j := fun j => mul_nonneg (pow_nonneg hr _) (hn _)
  have hlen : a+1-lo = n+1 := by dsimp [n]; omega
  have hidx : ∀ j : ℕ, a-(lo+j) = n-j := by
    intro j
    dsimp [n]
    omega
  have hmass : layerMass r next m lo a = ∑ j ∈ range (n+1), w j := by
    simp only [layerMass, hlen, w]
  rw [hmass, hlen]
  simp only [hidx]
  change (∑ j ∈ range (n+1), w j * f (n-j)) ≤
    (∑ j ∈ range (n+1), w j) * geoPay ρ K f
  let W := ∑ j ∈ range (n+1), w j
  have hW : 0 ≤ W := sum_nonneg (fun j _ => hw j)
  have htail : ∀ h ∈ range n,
      (∑ j ∈ range (n-h), w j) ≤ ρ^(h+1)*W := by
    intro h hh
    have hh' := mem_range.mp hh
    by_cases hle : r ≤ ρ
    · have hs : lo ≤ a-(h+1) := by dsimp [n] at hh'; omega
      have ht : h+1 ≤ a := by omega
      have hraw := layer_tail r hr next hn hm m lo a (h+1) ha hs ht
      have hlen' : a-(h+1)+1-lo = n-h := by dsimp [n] at *; omega
      unfold layerMass at hraw
      rw [hlen', hlen] at hraw
      change (∑ j ∈ range (n-h), w j) ≤ r^(h+1)*W at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hr hle _) hW)
    · have he : ρ = 1 := hdom.resolve_left hle
      rw [he, one_pow, one_mul]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun j _ _ => hw j)
  rw [prefix_payoff_identity]
  change W*f 0 + (∑ h ∈ range n, (∑ j ∈ range (n-h), w j)*(f (h+1)-f h)) ≤
    W*geoPay ρ K f
  calc
    _ ≤ W*f 0 + ∑ h ∈ range n, (ρ^(h+1)*W)*(f (h+1)-f h) := by
      apply add_le_add_right
      exact sum_le_sum (fun h hh =>
        mul_le_mul_of_nonneg_right (htail h hh) (sub_nonneg.mpr (hf (by omega))))
    _ = W*geoPay ρ n f := by
      rw [geoPay_tail, mul_add, mul_sum]
      congr 1
      apply sum_congr rfl
      intro h _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (geoPay_cap_mono ρ hρ n K hK f hf) hW

/-- Unnormalized actual expectation. The current root cutoff is lo;
all children have lower cutoff zero. The payoff accumulates actual
weighted lags, not independently sampled lags. -/
def actualLagPay (r b : ℕ → ℝ) (F : ℝ → ℝ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _, _, x => F x
  | d+1, m, lo, a, w, x =>
    ∑ j ∈ range (a+1-lo), r w^(m-(lo+j)) *
      actualLagPay r b F d (m/2) 0 ((lo+j)/2) (2*w)
        (x+b w*((m-(lo+j) : ℕ) : ℝ))

def cutMass (r : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _, _ => 1
  | d+1, m, lo, a, w =>
    layerMass (r w) (fun j => mass r d (m/2) j (2*w)) m lo a

theorem cutMass_zero_lo (r : ℕ → ℝ) (d m a w : ℕ) :
    cutMass r d m 0 a w = mass r d m a w := by
  cases d <;> rfl

/-- Product reference law. The reference excess is freshly capped
geometric at each scale. p is an upper bound for the minimum lag, and
p+e for the current lag; next minimum is at most (p+e+1)/2. -/
def refLagPay (ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (F : ℝ → ℝ) :
    ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, _, _, _, x => F x
  | d+1, m, w, p, x =>
    geoPay (ρ w) (K m w) (fun e =>
      refLagPay ρ b K F d (m/2) (2*w)
        ((p+(e:ℝ)+1)/2) (x+b w*(p+(e:ℝ))))

theorem refLagPay_mono (ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (F : ℝ → ℝ)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hb : ∀ w, 0 ≤ b w) (hF : Monotone F)
    (d m w : ℕ) (p p' x x' : ℝ) (hp : p ≤ p') (hx : x ≤ x') :
    refLagPay ρ b K F d m w p x ≤ refLagPay ρ b K F d m w p' x' := by
  induction d generalizing m w p p' x x' with
  | zero => exact hF hx
  | succ d ih =>
    rw [refLagPay, refLagPay]
    apply geoPay_mono _ (hρ w) (hρ' w)
    intro e
    apply ih
    · linarith
    · exact add_le_add hx (mul_le_mul_of_nonneg_left
        (add_le_add_left hp _) (hb w))

/-- The two-step dyadic minimum-lag relation with integer rounding.
Crucially no probabilistic independence is used here. -/
theorem minimum_lag_next (m j : ℕ) (hj : j ≤ m) :
    2*((m/2-j/2 : ℕ) : ℝ) ≤ ((m-j : ℕ) : ℝ)+1 := by
  have h : 2*(m/2-j/2) ≤ m-j+1 := by omega
  exact_mod_cast h

/-- Arbitrary-depth actual-source stochastic domination by independent
capped geometric innovations. The left side has exactly the source
continuation mass, including root deletion lo=1. The reference bound
is valid for real-tilted and complex-modulus-reweighted ratios alike. -/
theorem actual_lag_compare (r ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (F : ℝ → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, r w ≤ ρ w ∨ ρ w = 1)
    (hb : ∀ w, 0 ≤ b w) (hK : ∀ m w, m ≤ K m w) (hF : Monotone F)
    (d m lo a w : ℕ) (p x : ℝ) (ha : a ≤ m) (hlo : lo ≤ a)
    (hp : ((m-a : ℕ) : ℝ) ≤ p) :
    actualLagPay r b F d m lo a w x ≤
      cutMass r d m lo a w * refLagPay ρ b K F d m w p x := by
  induction d generalizing m lo a w p x with
  | zero => simp [actualLagPay, cutMass, refLagPay]
  | succ d ih =>
    let next : ℕ → ℝ := fun j => mass r d (m/2) j (2*w)
    let f : ℕ → ℝ := fun e => refLagPay ρ b K F d (m/2) (2*w)
      ((p+(e:ℝ)+1)/2) (x+b w*(p+(e:ℝ)))
    have hf : Monotone f := by
      intro e e' he
      have he' : (e:ℝ) ≤ (e':ℝ) := by exact_mod_cast he
      apply refLagPay_mono ρ b K F hρ hρ' hb hF
      · linarith
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right he' p) (hb w)) x
    rw [actualLagPay, cutMass, refLagPay]
    change _ ≤ layerMass (r w) next m lo a * geoPay (ρ w) (K m w) f
    calc
      _ ≤ ∑ j ∈ range (a+1-lo),
          r w^(m-(lo+j))*next ((lo+j)/2)*f (a-(lo+j)) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hjm : lo+j ≤ m := by omega
        have hja : lo+j ≤ a := by omega
        have hl : ((m-(lo+j) : ℕ) : ℝ) ≤ p+((a-(lo+j) : ℕ) : ℝ) := by
          rw [show m-(lo+j) = (m-a)+(a-(lo+j)) by omega, Nat.cast_add]
          exact add_le_add_left hp _
        have hchild := minimum_lag_next m (lo+j) hjm
        have hpc : ((m/2-(lo+j)/2 : ℕ) : ℝ) ≤
            (p+((a-(lo+j) : ℕ) : ℝ)+1)/2 := by linarith
        have hx : x+b w*((m-(lo+j) : ℕ) : ℝ) ≤
            x+b w*(p+((a-(lo+j) : ℕ) : ℝ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hl (hb w)) x
        have hi := ih (m/2) 0 ((lo+j)/2) (2*w)
          ((p+((a-(lo+j) : ℕ) : ℝ)+1)/2)
          (x+b w*((m-(lo+j) : ℕ) : ℝ)) (by omega) (by omega) hpc
        rw [cutMass_zero_lo] at hi
        have hnext := mass_nonneg r hr d (m/2) ((lo+j)/2) (2*w)
        have hmove := refLagPay_mono ρ b K F hρ hρ' hb hF d (m/2) (2*w)
          ((p+((a-(lo+j) : ℕ) : ℝ)+1)/2)
          ((p+((a-(lo+j) : ℕ) : ℝ)+1)/2) _ _ le_rfl hx
        have hh := hi.trans (mul_le_mul_of_nonneg_left hmove hnext)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh (pow_nonneg (hr w) _)
      _ ≤ _ := layer_compare (r w) (ρ w) (hr w) (hρ w) (hdom w) next
        (fun j => mass_nonneg r hr d (m/2) j (2*w))
        (mass_mono r hr d (m/2) (2*w)) m lo a (K m w) ha hlo
        ((Nat.sub_le a lo).trans (ha.trans (hK m w))) f hf

/-- Increasing envelope of the signed square on the nonnegative ray.
The max with zero makes the payoff globally monotone. -/
def signedPay (h x : ℝ) : ℝ := max (h^2) ((max 0 x-h)^2)

theorem signedPay_mono (h : ℝ) : Monotone (signedPay h) := by
  intro x y hxy
  have hxy' : max 0 x ≤ max 0 y := max_le_max le_rfl hxy
  unfold signedPay
  apply max_le
  · exact le_max_left _ _
  · by_cases hs : max 0 x ≤ 2*h
    · have hh := mul_nonneg (le_max_left 0 x) (sub_nonneg.mpr hs)
      exact (show (max 0 x-h)^2 ≤ h^2 by nlinarith only [hh]).trans
        (le_max_left _ _)
    · have hh := mul_nonneg (sub_nonneg.mpr hxy')
        (show 0 ≤ max 0 y+max 0 x-2*h by
          have hgt : 2*h < max 0 x := lt_of_not_ge hs
          have hx0 : 0 ≤ max 0 x := le_max_left _ _
          have hy0 : 0 ≤ max 0 y := le_max_left _ _
          linarith)
      exact (show (max 0 x-h)^2 ≤ (max 0 y-h)^2 by nlinarith only [hh]).trans
        (le_max_right _ _)

theorem signedPay_envelope (h y z : ℝ) (hy : 0 ≤ y) (hz : y ≤ z) :
    (h-y)^2 ≤ signedPay h z := by
  have hh : (h-y)^2 ≤ signedPay h y := by
    unfold signedPay
    rw [max_eq_right hy]
    calc
      (h-y)^2 = (y-h)^2 := by ring
      _ ≤ _ := le_max_right _ _
  exact hh.trans (signedPay_mono h hz)

theorem signedPay_upper (h z : ℝ) (hz : 0 ≤ z) :
    signedPay h z ≤ h^2+(z-h)^2 := by
  unfold signedPay
  rw [max_eq_right hz]
  exact max_le (by nlinarith only [sq_nonneg (z-h)]) (by nlinarith only [sq_nonneg h])

/-- Literal root-deleted signed-payoff comparison, with the actual
modulus-reweighted ratio and an arbitrary dominating reference.
The full numerator uses lo=0 in actual_lag_compare instead. -/
theorem modulus_root_signed_pay (t : ℂ) (ρ b : ℕ → ℝ)
    (K : ℕ → ℕ → ℕ) (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, factorRatio (complexA t) (complexB t) w ≤ ρ w ∨ ρ w = 1)
    (hb : ∀ w, 0 ≤ b w) (hK : ∀ m w, m ≤ K m w)
    (d m : ℕ) (hm : 1 ≤ m) (h : ℝ) :
    actualLagPay (factorRatio (complexA t) (complexB t)) b (signedPay h)
        (d+1) m 1 m 1 0 ≤
      cutMass (factorRatio (complexA t) (complexB t)) (d+1) m 1 m 1 *
        refLagPay ρ b K (signedPay h) (d+1) m 1 0 0 := by
  apply actual_lag_compare _ _ _ _ _ (complex_ratio_nonneg t) hρ hρ' hdom hb hK
    (signedPay_mono h) (d+1) m 1 m 1 0 0 le_rfl hm
  simp

end

#print axioms prefix_payoff_identity
#print axioms layer_compare
#print axioms actual_lag_compare
#print axioms signedPay_envelope
#print axioms modulus_root_signed_pay

end Swarm.BBFM7.AdaptivePhase
