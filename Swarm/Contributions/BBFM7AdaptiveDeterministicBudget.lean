import Swarm.Contributions.BBFM7ActualMixtureError
import Mathlib.Tactic

/-!
Exact deterministic costs for the polar large-tilt argument.  The dyadic
tail is summed for arbitrary depth, not truncated by a numerical test.
The definitions use the variance divided by the source tilt, so that
every cost is normalized by N=m*z before any rounding.
-/
namespace Swarm.BBFM7.AdaptiveDeterministicBudget

open Finset
open SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open scoped BigOperators

noncomputable section
set_option maxRecDepth 10000

def W (i : ℕ) : ℕ := 2^i

private lemma Wpos (i : ℕ) : 0 < W i := by
  unfold W
  positivity

private lemma Wstep (i : ℕ) : W (i+1) = 2*W i := by
  simp [W, pow_succ, mul_comm]

private lemma Wge4 (i : ℕ) (hi : 2 ≤ i) : 4 ≤ W i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold W
  rw [pow_add]
  have h : 0 < (2:ℕ)^j := by positivity
  norm_num
  omega

private lemma pow01 (z : ℝ) (hz : 0 ≤ z) (h1 : z ≤ 1) (n : ℕ) :
    z^n ≤ 1 := by
  simpa using pow_le_pow_left₀ hz h1 n

private lemma pow_antitone (z : ℝ) (hz : 0 ≤ z) (h1 : z ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : z^b ≤ z^a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  calc
    _ ≤ z^a*1 := mul_le_mul_of_nonneg_left (pow01 z hz h1 j) (pow_nonneg hz _)
    _ = _ := mul_one _

def major (i : ℕ) : ℝ :=
  (W i:ℝ)^3*(1/3:ℝ)^(W i-1)

private lemma major_nonneg (i : ℕ) : 0 ≤ major i := by
  unfold major
  positivity

/-- One exact geometric contraction for every dyadic index beyond two. -/
theorem major_step (i : ℕ) (hi : 2 ≤ i) :
    2*major (i+1) ≤ major i := by
  have hw := Wpos i
  have hsub : W (i+1)-1=(W i-1)+W i := by
    rw [Wstep]
    omega
  have heq : major (i+1)=8*(1/3:ℝ)^(W i)*major i := by
    unfold major
    rw [hsub,pow_add,Wstep]
    push_cast
    ring
  have hp := pow_antitone (1/3:ℝ) (by norm_num) (by norm_num) (Wge4 i hi)
  have hc : 16*(1/3:ℝ)^(W i) ≤ 1 := by
    norm_num at hp
    linarith
  rw [heq]
  have h := mul_le_mul_of_nonneg_right hc (major_nonneg i)
  linarith only [h]

/-- Keep the terminal remainder in the induction.  This avoids any
infinite-series convergence or externally supplied maximum depth. -/
theorem major_tail (n : ℕ) :
    (∑ j ∈ range n, major (6+j)) + 2*major (6+n) ≤ 2*major 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := major_step (6+n) (by omega)
    have he : 6+(n+1)=(6+n)+1 := by omega
    rw [he]
    linarith only [ih,h]

private lemma major6_bound : 64*major 6 < (1/10^12:ℝ) := by
    have h27 : (1/3:ℝ)^3 ≤ (1/10:ℝ) := by norm_num
    have h1 : (1/3:ℝ)^63 ≤ (1/10:ℝ)^21 := by
      rw [show (63:ℕ) = 3 * 21 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h27 21
    have h64 : (W 6 : ℝ) = 64 := by unfold W; norm_num
    have h63 : W 6 - 1 = 63 := by decide
    have hbig : (64:ℝ) * (64:ℝ)^3 < (10:ℝ)^9 := by
      have hlt : (64:ℝ) < (10:ℝ)^2 := by norm_num
      have hp4 : (64:ℝ)^4 < ((10:ℝ)^2)^4 := pow_lt_pow_left₀ hlt (by norm_num) (by decide)
      have hp9 : ((10:ℝ)^2)^4 < (10:ℝ)^9 := by rw [← pow_mul]; exact pow_lt_pow_right₀ (by norm_num) (by decide)
      calc (64:ℝ) * (64:ℝ)^3 = (64:ℝ)^4 := by ring
        _ < (10:ℝ)^9 := hp4.trans hp9
    have h10 : (10:ℝ)^9 * (1/10:ℝ)^21 = (1/10^12:ℝ) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, show (21:ℕ) = 9 + 12 by decide, pow_add,
        div_mul_eq_div_div, div_self (by positivity : (10:ℝ)^9 ≠ 0)]
    calc
      64 * major 6 = (64:ℝ) * (64:ℝ)^3 * (1/3:ℝ)^63 := by unfold major; rw [h64, h63]; ring
      _ ≤ (64:ℝ) * (64:ℝ)^3 * (1/10:ℝ)^21 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < (10:ℝ)^9 * (1/10:ℝ)^21 := mul_lt_mul_of_pos_right hbig (by positivity)
      _ = (1/10^12:ℝ) := h10

theorem tail_pad (n : ℕ) :
    (∑ j ∈ range n, 32*major (6+j)) ≤ (1/10^12:ℝ) := by
  rw [← Finset.mul_sum]
  have h := major_tail n
  have hn := major_nonneg (6+n)
  have hc := major6_bound
  have hsum : ∑ j ∈ range n, major (6 + j) ≤ 2 * major 6 :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hn)) h
  calc
    32 * ∑ j ∈ range n, major (6 + j)
      ≤ 32 * (2 * major 6) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 64 * major 6 := by rw [← mul_assoc]; norm_num
    _ ≤ (1/10^12:ℝ) := hc.le

def ratio (z : ℝ) (w : ℕ) : ℝ := z^(w-1)/(1+z^w)^2
def lowRatio (l u : ℝ) (w : ℕ) : ℝ := l^(w-1)/(1+u^w)^2
def highRatio (l u : ℝ) (w : ℕ) : ℝ := u^(w-1)/(1+l^w)^2

private lemma ratio_nonneg (z : ℝ) (hz : 0 ≤ z) (w : ℕ) :
    0 ≤ ratio z w := by
  unfold ratio
  positivity

private lemma ratio_le_power (z : ℝ) (hz : 0 ≤ z) (w : ℕ) :
    ratio z w ≤ z^(w-1) := by
  unfold ratio
  have hp : 0 ≤ z^w := pow_nonneg hz _
  have hd : 1 ≤ (1+z^w)^2 := by nlinarith only [hp,sq_nonneg (z^w)]
  exact div_le_self (pow_nonneg hz _) hd

/-- Both directions hold at every real tilt in a cell, including l=0. -/
theorem ratio_cell (l z u : ℝ) (hl : 0 ≤ l) (hlz : l ≤ z)
    (hzu : z ≤ u) (w : ℕ) :
    lowRatio l u w ≤ ratio z w ∧ ratio z w ≤ highRatio l u w := by
  have hz := hl.trans hlz
  have hu := hz.trans hzu
  have hL := pow_le_pow_left₀ hl hlz w
  have hU := pow_le_pow_left₀ hz hzu w
  have hL' := pow_le_pow_left₀ hl hlz (w-1)
  have hU' := pow_le_pow_left₀ hz hzu (w-1)
  have hdL : 0 < (1+l^w)^2 := by positivity
  have hdZ : 0 < (1+z^w)^2 := by positivity
  have hdU : 0 < (1+u^w)^2 := by positivity
  have hdsL : (1+l^w)^2 ≤ (1+z^w)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hL]) 2
  have hdsU : (1+z^w)^2 ≤ (1+u^w)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hU]) 2
  unfold lowRatio ratio highRatio
  constructor
  · calc
      _ ≤ z^(w-1)/(1+u^w)^2 := div_le_div_of_nonneg_right hL' hdU.le
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hz _) hdZ hdsU
  · calc
      _ ≤ u^(w-1)/(1+z^w)^2 := div_le_div_of_nonneg_right hU' hdZ.le
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hu _) hdL hdsL

theorem variance_ratio (z : ℝ) (hz : 0 ≤ z) (w : ℕ) (hw : 0 < w) :
    variance (probability (z^w)) = z*ratio z w := by
  have he : z*z^(w-1)=z^w := by
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ w by omega)]
  unfold variance probability ratio
  have hn : (1+z^w) ≠ 0 := by positivity
  field_simp [hn]
  rw [he]
  ring

def phaseRatio (z : ℝ) (w : ℕ) : ℝ := (1-z^w)/(1+z^w)
def den (z : ℝ) (w : ℕ) : ℝ :=
  1-z*ratio z w*min 4 (((w:ℝ)/4)^2)

private lemma phaseRatio_bounds (z : ℝ) (hz : 0 ≤ z) (h1 : z ≤ 1) (w : ℕ) :
    0 ≤ phaseRatio z w ∧ phaseRatio z w ≤ 1 := by
  have hp := pow01 z hz h1 w
  have hpn := pow_nonneg hz w
  unfold phaseRatio
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · exact (div_le_iff₀ (by positivity)).2 (by linarith)

/-- The true polar denominator is at least a quarter, uniformly in
stride, with no numerical guard or small-angle limiting argument. -/
theorem den_ge (z : ℝ) (hz : 0 ≤ z) (h1 : z ≤ 1/3) (w : ℕ) (hw : 0 < w) :
    (1/4:ℝ) ≤ den z w := by
  let u := z^w
  have hu : 0 ≤ u := pow_nonneg hz _
  have hu1 : u ≤ 1/3 := by
    calc
      u ≤ z^1 := pow_antitone z hz (by linarith) (by omega)
      _ ≤ _ := by simpa using h1
  have hv : u/(1+u)^2 ≤ (3/16:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg (show 0 ≤ 1-3*u by linarith)
      (show 0 ≤ 3-u by linarith)]
  have hv' : z*ratio z w = u/(1+u)^2 := by
    unfold ratio u
    have he : z*z^(w-1)=z^w := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ w by omega)]
    rw [← mul_div_assoc,he]
  have hn : 0 ≤ min 4 (((w:ℝ)/4)^2) := le_min (by norm_num) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hv hn
  have hmin := mul_le_mul_of_nonneg_left (min_le_left (4:ℝ) (((w:ℝ)/4)^2))
    (show 0 ≤ (3/16:ℝ) by norm_num)
  unfold den
  rw [hv']
  linarith only [hm,hmin]

/-- These are the exact normalized group costs in #462: the quartic
row is twice that evaluator's C4 row, as in its final payment. -/
def vRow (z : ℝ) (w : ℕ) : ℝ := 2*(w:ℝ)*ratio z w
def jRow (z : ℝ) (w : ℕ) : ℝ :=
  (w:ℝ)^2*max (2*ratio z w*phaseRatio z w/den z w)
    (8*ratio z (2*w)*phaseRatio z (2*w)/den z (2*w))
def qRow (z : ℝ) (w : ℕ) : ℝ :=
  (w:ℝ)^3*ratio z w*(z*ratio z w)/den z w

/-- All three actual normalized costs have a common positive dyadic
majorant. The constants are independent of row, tilt and depth. -/
theorem row_major (z : ℝ) (hz : 0 ≤ z) (h1 : z ≤ 1/3) (i : ℕ) :
    vRow z (W i) ≤ 32*major i ∧
    jRow z (W i) ≤ 32*major i ∧
    qRow z (W i) ≤ 32*major i := by
  let w := W i
  have hw := Wpos i
  have hw1 : (1:ℝ) ≤ (w:ℝ) := by exact_mod_cast hw
  have hz1 : z ≤ 1 := by linarith
  let X := (1/3:ℝ)^(w-1)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hr : ratio z w ≤ X := (ratio_le_power z hz w).trans
    (pow_le_pow_left₀ hz h1 _)
  have hr2 : ratio z (2*w) ≤ X := by
    apply (ratio_le_power z hz (2*w)).trans
    apply (pow_antitone z hz hz1 (show w-1 ≤ 2*w-1 by omega)).trans
    exact pow_le_pow_left₀ hz h1 _
  have hd := den_ge z hz h1 w hw
  have hd2 := den_ge z hz h1 (2*w) (by omega)
  have hp := phaseRatio_bounds z hz hz1 w
  have hp2 := phaseRatio_bounds z hz hz1 (2*w)
  have hn := ratio_nonneg z hz w
  have hn2 := ratio_nonneg z hz (2*w)
  have hprod : ratio z w*phaseRatio z w ≤ X := by
    calc
      _ ≤ ratio z w*1 := mul_le_mul_of_nonneg_left hp.2 hn
      _ ≤ _ := by simpa using hr
  have hprod2 : ratio z (2*w)*phaseRatio z (2*w) ≤ X := by
    calc
      _ ≤ ratio z (2*w)*1 := mul_le_mul_of_nonneg_left hp2.2 hn2
      _ ≤ _ := by simpa using hr2
  have hj1 : 2*ratio z w*phaseRatio z w/den z w ≤ 32*X := by
    apply (div_le_iff₀ (by linarith only [hd])).2
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 32*X by positivity)
    nlinarith only [h,hprod,hX]
  have hj2 : 8*ratio z (2*w)*phaseRatio z (2*w)/den z (2*w) ≤ 32*X := by
    apply (div_le_iff₀ (by linarith only [hd2])).2
    have h := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 32*X by positivity)
    nlinarith only [h,hprod2]
  have hr1 : ratio z w ≤ 1 := (ratio_le_power z hz w).trans
    (pow01 z hz hz1 _)
  have hzr : z*ratio z w ≤ 1 := by
    calc
      _ ≤ z*1 := mul_le_mul_of_nonneg_left hr1 hz
      _ ≤ _ := by simpa using hz1
  have hqprod : ratio z w*(z*ratio z w) ≤ X := by
    calc
      _ ≤ ratio z w*1 := mul_le_mul_of_nonneg_left hzr hn
      _ ≤ _ := by simpa using hr
  have hq : ratio z w*(z*ratio z w)/den z w ≤ 32*X := by
    apply (div_le_iff₀ (by linarith only [hd])).2
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 32*X by positivity)
    nlinarith only [h,hqprod,hX]
  have hw2 : (w:ℝ) ≤ (w:ℝ)^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ (w:ℝ)-1 by linarith)
      (show 0 ≤ (w:ℝ)*((w:ℝ)+1) by positivity)]
  have hw3 : (w:ℝ)^2 ≤ (w:ℝ)^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ (w:ℝ)-1 by linarith) (sq_nonneg (w:ℝ))]
  change 2*(w:ℝ)*ratio z w ≤ 32*((w:ℝ)^3*X) ∧
    (w:ℝ)^2*max (2*ratio z w*phaseRatio z w/den z w)
       (8*ratio z (2*w)*phaseRatio z (2*w)/den z (2*w)) ≤ 32*((w:ℝ)^3*X) ∧
    (w:ℝ)^3*ratio z w*(z*ratio z w)/den z w ≤ 32*((w:ℝ)^3*X)
  refine ⟨?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(w:ℝ) by positivity)
    have h' := mul_le_mul_of_nonneg_right hw2 hX
    nlinarith only [h,h',mul_nonneg (pow_nonneg (show 0 ≤ (w:ℝ) by positivity) 3) hX]
  · have h := mul_le_mul_of_nonneg_left (max_le hj1 hj2) (sq_nonneg (w:ℝ))
    have h' := mul_le_mul_of_nonneg_right hw3 hX
    nlinarith only [h,h']
  · have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ (w:ℝ)^3 by positivity)
    calc
      _ = (w:ℝ)^3*(ratio z w*(z*ratio z w)/den z w) := by ring
      _ ≤ _ := by linarith only [h]

/-- All omitted levels are paid by the same literal rational pad in
the adaptive-cell evaluator, independently of the exhausting depth. -/
theorem deterministic_tail (z : ℝ) (hz : 0 ≤ z) (h1 : z ≤ 1/3) (n : ℕ) :
    (∑ j ∈ range n, vRow z (W (6+j))) ≤ (1/10^12:ℝ) ∧
    (∑ j ∈ range n, jRow z (W (6+j))) ≤ (1/10^12:ℝ) ∧
    (∑ j ∈ range n, qRow z (W (6+j))) ≤ (1/10^12:ℝ) := by
  refine ⟨?_,?_,?_⟩
  · exact (Finset.sum_le_sum (fun j _ => (row_major z hz h1 (6+j)).1)).trans
      (tail_pad n)
  · exact (Finset.sum_le_sum (fun j _ => (row_major z hz h1 (6+j)).2.1)).trans
      (tail_pad n)
  · exact (Finset.sum_le_sum (fun j _ => (row_major z hz h1 (6+j)).2.2)).trans
      (tail_pad n)

/-- The continuous normalized reference-variance upper budget, tied
to the existing literal refVariance (not to a new free variance). -/
theorem refVariance_upper (d m : ℕ) (z u l : ℝ) (hd : 6 ≤ d)
    (hz : 0 ≤ z) (h1 : z ≤ 1/3) (hl : 0 ≤ l) (hlz : l ≤ z) (hzu : z ≤ u) :
    refVariance d m z ≤ ((m:ℝ)*z)*
      ((∑ i ∈ range 6, 2*(W i:ℝ)*highRatio l u (W i))+1/10^12) := by
  have hsum : refVariance d m z ≤ ((m:ℝ)*z)*(∑ i ∈ range d, vRow z (W i)) := by
    unfold refVariance
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hf : (m/W i)*W i ≤ m := Nat.div_mul_le_self _ _
    have hfc : ((m/W i:ℕ):ℝ)*(W i:ℝ) ≤ (m:ℝ) := by exact_mod_cast hf
    have hc : ((2:ℝ)^i) = (W i:ℝ) := by simp [W]
    rw [levelRow_div,levelTilt_pow, hc]
    change 2*((m/W i:ℕ):ℝ)*(W i:ℝ)^2*variance (probability (z^W i)) ≤ _
    rw [variance_ratio z hz _ (Wpos i)]
    unfold vRow
    have h := mul_le_mul_of_nonneg_right hfc
      (show 0 ≤ 2*z*(W i:ℝ)*ratio z (W i) by
        exact mul_nonneg (by positivity) (ratio_nonneg z hz _))
    nlinarith only [h]
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Finset.sum_range_add]
  have hh : (∑ i ∈ range 6, vRow z (W i)) ≤
      ∑ i ∈ range 6, 2*(W i:ℝ)*highRatio l u (W i) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (ratio_cell l z u hl hlz hzu _).2
      (by positivity)
  exact add_le_add hh (deterministic_tail z hz h1 n).1

end
end Swarm.BBFM7.AdaptiveDeterministicBudget

#print axioms Swarm.BBFM7.AdaptiveDeterministicBudget.deterministic_tail
#print axioms Swarm.BBFM7.AdaptiveDeterministicBudget.refVariance_upper
