import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace Swarm.BBFM7.ModerateHighArc
open Finset MeasureTheory Set
open scoped BigOperators Interval
noncomputable section

def rate (M v : ℝ) : ℝ := 2*(1-2/M)*v*(23/48)^2

/-- The exact sine constant of the original ledger, uniform over the
whole exterior arc. -/
theorem cosine_gap (t : ℝ) (ht : 1 ≤ t) (htπ : t ≤ Real.pi) :
    2*(23/48:ℝ)^2 ≤ 1-Real.cos t := by
  have hs := Real.sin_ge_sub_cube (x := (1/2:ℝ)) (by norm_num)
  have hs' : (23/48:ℝ) ≤ Real.sin (1/2) := by norm_num at hs ⊢; linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/48) hs' 2
  have hc := Real.cos_two_mul_eq_one_sub (1/2:ℝ)
  have hm := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1) htπ ht
  norm_num at hc
  nlinarith only [hsq,hc,hm]

/-- Unit-factor decay for the actual complex evaluation, with a
directed lower bound v on the logistic variance. -/
theorem unit_decay (z v : ℝ) (t : ℂ) (hz : 0 ≤ z)
    (_hv : 0 ≤ v) (hvr : v ≤ z/(1+z)^2)
    (ht : ‖t‖ = z) (hre : t.re ≤ (1-2*(23/48:ℝ)^2)*z) :
    ‖1+t‖ ≤ Real.exp (-2*v*(23/48)^2)*(1+z) := by
  have hsq : ‖1+t‖^2 = 1+2*t.re+z^2 := by
    have h := Complex.sq_norm t
    rw [ht,Complex.normSq_apply] at h
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add]
    nlinarith only [h]
  have hvz := (le_div_iff₀ (show 0 < (1+z)^2 by positivity)).1 hvr
  have h1 : ‖1+t‖^2 ≤ (1+z)^2*(1-4*v*(23/48)^2) := by
    rw [hsq]
    nlinarith only [hre,mul_le_mul_of_nonneg_left hvz (by norm_num : (0:ℝ)≤4*(23/48)^2)]
  have he := Real.add_one_le_exp (-4*v*(23/48)^2)
  have h2 := mul_le_mul_of_nonneg_left (show 1-4*v*(23/48)^2 ≤ Real.exp (-4*v*(23/48)^2) by linarith only [he]) (sq_nonneg (1+z))
  have h3 : (Real.exp (-2*v*(23/48)^2)*(1+z))^2 =
      (1+z)^2*Real.exp (-4*v*(23/48)^2) := by
    rw [mul_pow,pow_two (Real.exp _),← Real.exp_add,
      show -2*v*(23/48)^2 + -2*v*(23/48)^2 = -4*v*(23/48)^2 by ring]
    exact mul_comm _ _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h1.trans (h2.trans (le_of_eq h3.symm)))

/-- Ceiling-half, rather than floor-half, pays exactly exp(-m*v).
The actual root tail is bounded by rho^h, not an independent law. -/
theorem bad_exponent (m : ℕ) (r v : ℝ)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (hrv : r ≤ 1-2*v) :
    r^((m+1)/2) ≤ Real.exp (-(m:ℝ)*v) := by
  have he := Real.add_one_le_exp (-2*v)
  have hr' : r ≤ Real.exp (-2*v) := by linarith only [hrv,he]
  have hp := pow_le_pow_left₀ hr hr' ((m+1)/2)
  rw [← Real.exp_nat_mul] at hp
  apply hp.trans
  apply Real.exp_le_exp.mpr
  have hn : m ≤ 2*((m+1)/2) := by omega
  have hn' : (m:ℝ) ≤ 2*(((m+1)/2:ℕ):ℝ) := by exact_mod_cast hn
  nlinarith only [mul_le_mul_of_nonneg_right hn' hv]

/-- Every index outside the root bad prefix has enough unit factors.
The exact ledger's floor-loss factor is weaker than this sharp bound. -/
theorem good_exponent (m M j : ℕ) (v : ℝ)
    (hM : 2 ≤ M) (_hm : M ≤ m) (hj : m ≤ 2*j) (hv : 0 ≤ v) :
    (Real.exp (-2*v*(23/48)^2))^(2*j) ≤
      Real.exp (-(m:ℝ)*rate M v) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hj' : (m:ℝ) ≤ ((2*j:ℕ):ℝ) := by exact_mod_cast hj
  have hM' : (0:ℝ) < M := by exact_mod_cast (by omega : 0<M)
  have h1 := mul_le_mul_of_nonneg_right hj' (show 0 ≤ 2*v*(23/48)^2 by positivity)
  have h2 : 2*(1-2/(M:ℝ))*v*(23/48)^2 ≤ 2*v*(23/48)^2 := by
    have h := mul_nonneg (show 0 ≤ 2/(M:ℝ) by positivity) (show 0 ≤ 2*v*(23/48)^2 by positivity)
    nlinarith only [h]
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
  unfold rate
  nlinarith only [h1,h3]

/-- A deterministic finite sum split. It needs only the actual bad
prefix mass bound; no independence or pointwise high-arc hypothesis
on the entire path law is used. -/
theorem root_split_bound (n b : ℕ) (f g : ℕ → ℝ) (A B : ℝ)
    (hb : b ≤ n) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hf : ∀ i, 0 ≤ f i) (hplain : ∀ i, g i ≤ f i)
    (hgood : ∀ i, g (b+i) ≤ A*f (b+i))
    (hbad : (∑ i ∈ range b,f i) ≤ B*(∑ i ∈ range n,f i)) :
    (∑ i ∈ range n,g i) ≤ (A+B)*(∑ i ∈ range n,f i) := by
  have hn : b+(n-b)=n := by omega
  have hsplit : (∑ i ∈ range n,g i) =
      (∑ i ∈ range b,g i)+(∑ i ∈ range (n-b),g (b+i)) := by
    conv_lhs => rw [← hn,Finset.sum_range_add]
  have hsplit' : (∑ i ∈ range n,f i) =
      (∑ i ∈ range b,f i)+(∑ i ∈ range (n-b),f (b+i)) := by
    conv_lhs => rw [← hn,Finset.sum_range_add]
  have h1 := Finset.sum_le_sum (s:=range b) (fun i _ => hplain i)
  have h2 : (∑ i ∈ range (n-b),g (b+i)) ≤ A*(∑ i ∈ range (n-b),f (b+i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hgood i)
  have h3 : (∑ i ∈ range (n-b),f (b+i)) ≤ ∑ i ∈ range n,f i := by
    rw [hsplit']
    linarith only [Finset.sum_nonneg (s:=range b) (fun i _ => hf i)]
  have h4 := mul_le_mul_of_nonneg_left h3 hA
  rw [hsplit]
  nlinarith only [h1,h2,h4,hbad]

end
#print axioms cosine_gap
#print axioms unit_decay
#print axioms bad_exponent
#print axioms good_exponent
#print axioms root_split_bound
end Swarm.BBFM7.ModerateHighArc
