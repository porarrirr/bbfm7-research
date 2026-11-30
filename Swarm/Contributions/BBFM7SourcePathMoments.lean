import Swarm.Contributions.BBFM7SourcePathKernel
import Mathlib.Tactic

/-! Finite-sum geometric domination. In particular these moment statements
apply to the literal source weights, not an assumed independent lag law.
The affine test avoids infinite series, measure theory and stochastic
couplings in the first/second moment and moment-generating function bounds.
-/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel

noncomputable def weighted (w f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, w i * f i

lemma weighted_add (w f g : ℕ → ℝ) (n : ℕ) :
    weighted w (fun i => f i + g i) n = weighted w f n + weighted w g n := by
  simp only [weighted, mul_add, Finset.sum_add_distrib]

lemma weighted_sub (w f g : ℕ → ℝ) (n : ℕ) :
    weighted w (fun i => f i - g i) n = weighted w f n - weighted w g n := by
  simp only [weighted, mul_sub, Finset.sum_sub_distrib]

lemma weighted_scale (w f : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    weighted w (fun i => c * f i) n = c * weighted w f n := by
  unfold weighted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Shift one index in an arbitrary nonnegative test vanishing at zero.
This single finite identity yields all geometric moment payments. -/
theorem affine_test (w f : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i)
    (hzero : f 0 = 0) (hstep : ∀ i, w (i+1) ≤ r * w i) :
    weighted w f (n+1) ≤ r * weighted w (fun i => f (i+1)) (n+1) := by
  unfold weighted
  rw [Finset.sum_range_succ' (fun i => w i * f i) n]
  simp only [hzero, mul_zero, add_zero]
  calc
    _ ≤ ∑ i ∈ range n, (r * w i) * f (i+1) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hstep i) (hf _))
    _ = r * (∑ i ∈ range n, w i * f (i+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hr
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (hw n) (hf (n+1)))

theorem finite_tail (w : ℕ → ℝ) (r : ℝ) (n h : ℕ)
    (hr : 0 ≤ r) (hstep : ∀ i, w (i+1) ≤ r * w i) :
    (∑ i ∈ range n, w (i+h)) ≤ r^h * ∑ i ∈ range n, w i := by
  have hp : ∀ i, w (i+h) ≤ r^h * w i := by
    induction h with
    | zero => intro i; simp
    | succ h ih =>
      intro i
      calc
        _ ≤ r * w (i+h) := by simpa [Nat.add_assoc] using hstep (i+h)
        _ ≤ r * (r^h * w i) := mul_le_mul_of_nonneg_left (ih i) hr
        _ = _ := by rw [pow_succ]; ring
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hp i)

/-- E e <= r/(1-r), expressed without division or a normalized law. -/
theorem first_moment_payment (w : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hw : ∀ i, 0 ≤ w i)
    (hstep : ∀ i, w (i+1) ≤ r*w i) :
    (1-r)*weighted w (fun i => (i:ℝ)) (n+1) ≤
      r*weighted w (fun _ => 1) (n+1) := by
  have h := affine_test w (fun i => (i:ℝ)) r n hr hw
    (fun i => by positivity) (by simp) hstep
  have he : (fun i : ℕ => ((i+1:ℕ):ℝ)) = (fun i : ℕ => (i:ℝ)+1) := by
    funext i
    simp
  change weighted w (fun i => (i:ℝ)) (n+1) ≤
    r*weighted w (fun i : ℕ => ((i+1:ℕ):ℝ)) (n+1) at h
  rw [he, weighted_add] at h
  nlinarith only [h]

/-- E e^2 <= r(1+r)/(1-r)^2. The proof uses only finite sums. -/
theorem second_moment_payment (w : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hstep : ∀ i, w (i+1) ≤ r*w i) :
    (1-r)^2*weighted w (fun i => (i:ℝ)^2) (n+1) ≤
      r*(1+r)*weighted w (fun _ => 1) (n+1) := by
  have h := affine_test w (fun i => (i:ℝ)^2) r n hr hw
    (fun i => sq_nonneg _) (by simp) hstep
  have he : (fun i : ℕ => ((i+1:ℕ):ℝ)^2) =
      (fun i : ℕ => (i:ℝ)^2 + 2*(i:ℝ) + 1) := by
    funext i
    push_cast
    ring
  change weighted w (fun i => (i:ℝ)^2) (n+1) ≤
    r*weighted w (fun i : ℕ => ((i+1:ℕ):ℝ)^2) (n+1) at h
  rw [he] at h
  simp only [weighted_add, weighted_scale] at h
  have h2 : (1-r)*weighted w (fun i => (i:ℝ)^2) (n+1) ≤
      r*(2*weighted w (fun i => (i:ℝ)) (n+1) +
        weighted w (fun _ => 1) (n+1)) := by
    nlinarith only [h]
  have h1 := first_moment_payment w r n hr hw hstep
  have h2' := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hr1)
  have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*r by positivity)
  nlinarith only [h1', h2']

/-- E v^e <= (1-r)/(1-rv), for rv<1. Instead of summing an infinite
geometric tail, use the affine recurrence of the test v^i-1. -/
theorem geometric_mgf_payment (w : ℕ → ℝ) (r v : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hv : 1 ≤ v) (hw : ∀ i, 0 ≤ w i)
    (hstep : ∀ i, w (i+1) ≤ r*w i) :
    (1-r*v)*weighted w (fun i => v^i) (n+1) ≤
      (1-r)*weighted w (fun _ => 1) (n+1) := by
  have hpow (i : ℕ) : 1 ≤ v^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have hp : 0 ≤ v^i := le_trans (by norm_num) ih
      exact ih.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hp)
  have h := affine_test w (fun i => v^i-1) r n hr hw
    (fun i => sub_nonneg.mpr (hpow i)) (by simp) hstep
  have he : (fun i : ℕ => v^(i+1)-1) =
      (fun i => v*(v^i-1)+(v-1)*1) := by
    funext i
    rw [pow_succ]
    ring
  rw [he] at h
  simp only [weighted_add, weighted_scale, weighted_sub] at h
  nlinarith only [h]

/-- Source-level moment bounds on every actual conditional dyadic prefix,
including the positive-core top law. No generic moment premise remains. -/
theorem actual_excess_moments (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 < z) :
    let w := excessWeight m a b z
    let n := a-b
    (1-rho z)*weighted w (fun i => (i:ℝ)) (n+1) ≤
        rho z*weighted w (fun _ => 1) (n+1) ∧
    (1-rho z)^2*weighted w (fun i => (i:ℝ)^2) (n+1) ≤
        rho z*(1+rho z)*weighted w (fun _ => 1) (n+1) := by
  dsimp
  exact ⟨first_moment_payment _ _ _ (rho_nonneg z)
    (excessWeight_nonneg m a b z hz.le) (excessWeight_step m a b ha z hz),
    second_moment_payment _ _ _ (rho_nonneg z) (rho_lt_one z hz).le
      (excessWeight_nonneg m a b z hz.le) (excessWeight_step m a b ha z hz)⟩

theorem actual_excess_mgf (m a b : ℕ) (ha : a ≤ m)
    (z v : ℝ) (hz : 0 < z) (hv : 1 ≤ v) :
    (1-rho z*v)*weighted (excessWeight m a b z) (fun i => v^i) (a-b+1) ≤
      (1-rho z)*weighted (excessWeight m a b z) (fun _ => 1) (a-b+1) :=
  geometric_mgf_payment _ _ _ _ (rho_nonneg z) hv
    (excessWeight_nonneg m a b z hz.le) (excessWeight_step m a b ha z hz)

theorem actual_excess_tail (m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 < z) (h : ℕ) :
    (∑ i ∈ range (a-b+1), excessWeight m a b z (i+h)) ≤
      rho z^h * ∑ i ∈ range (a-b+1), excessWeight m a b z i :=
  finite_tail _ _ _ _ (rho_nonneg z) (excessWeight_step m a b ha z hz)

/-- An elementary square payment replaces Minkowski for the lag recursion.
It is deliberately affine in the previous square, excess and excess
square, so the next lemma needs no independence. -/
theorem lag_square_pointwise (l p e : ℝ) (hl : 0 ≤ l) (hp : 0 ≤ p)
    (he : 0 ≤ e) (h : l ≤ (p+1)/2+e) :
    l^2 ≤ p^2/2+2*e^2+2*e+1/2 := by
  have hs : l^2 ≤ ((p+1)/2+e)^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (p+1)/2+e+l by linarith)
    nlinarith only [hm]
  nlinarith only [hs, sq_nonneg (p/2-e-1/2)]

/-- For rho<=8/15, the actual geometric excess moments are 8/7 and
184/49. A square bound of 21 (rather than 25) is invariant under the
lag recursion in ANY joint finite law having these moments. -/
theorem lag_square_invariant {ι : Type*} (s : Finset ι) (w l p e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hl : ∀ i ∈ s, 0 ≤ l i)
    (hp : ∀ i ∈ s, 0 ≤ p i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hrec : ∀ i ∈ s, l i ≤ (p i+1)/2+e i)
    (hW : (∑ i ∈ s, w i) = 1)
    (hP : (∑ i ∈ s, w i*(p i)^2) ≤ 21)
    (hE : (∑ i ∈ s, w i*e i) ≤ 8/7)
    (hE2 : (∑ i ∈ s, w i*(e i)^2) ≤ 184/49) :
    (∑ i ∈ s, w i*(l i)^2) ≤ 21 := by
  have hsum :
      (∑ i ∈ s, w i*(l i)^2) ≤
        ∑ i ∈ s, w i*((p i)^2/2+2*(e i)^2+2*e i+1/2) :=
    Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left
        (lag_square_pointwise _ _ _ (hl i hi) (hp i hi) (he i hi) (hrec i hi))
        (hw i hi))
  have hid :
      (∑ i ∈ s, w i*((p i)^2/2+2*(e i)^2+2*e i+1/2)) =
        (1/2)*(∑ i ∈ s, w i*(p i)^2) + 2*(∑ i ∈ s, w i*(e i)^2) +
          2*(∑ i ∈ s, w i*e i) + (1/2)*(∑ i ∈ s, w i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hid, hW] at hsum
  linarith only [hsum, hP, hE, hE2]

#print axioms actual_excess_moments
#print axioms actual_excess_mgf
#print axioms actual_excess_tail
#print axioms lag_square_invariant

end Swarm.BBFM7.SourcePathKernel
