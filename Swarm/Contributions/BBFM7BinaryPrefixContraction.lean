import BBFM.Binary.Results
import Mathlib.Tactic

open Finset

namespace Swarm.BBFM7.BinaryPrefixContraction

set_option linter.deprecated false

/-! Exact rational transition budget for the actual dyadic lag path.
The path measure, switching involution, Fourier inversion and terminal
margin are not formalized by this module. -/

def potential (a : ℕ) : ℚ :=
  if a ≤ 2 then 1 else if a = 3 then 2/3 else if a = 4 then 1/2 else 1/3

def tail (t : ℕ) : ℚ :=
  if t = 1 then 85/96 else if t = 2 then 37/96 else
  if t = 3 then 13/96 else if t = 4 then 5/96 else
  (1/2 : ℚ)^(t-1)/3

lemma potential_lower (a : ℕ) : (1/3 : ℚ) ≤ potential a := by
  unfold potential
  split_ifs <;> norm_num

lemma tail_nonneg (t : ℕ) : 0 ≤ tail t := by
  unfold tail
  split_ifs <;> positivity

lemma tail_step (t : ℕ) (ht : 1 ≤ t) :
    tail t - tail (t+1) = (1/2 : ℚ)^t * potential t := by
  by_cases h : t ≤ 4
  · interval_cases t <;> norm_num [tail, potential] at *
  · have h1 : t ≠ 1 := by omega
    have h2 : t ≠ 2 := by omega
    have h3 : t ≠ 3 := by omega
    have h4 : t ≠ 4 := by omega
    have h1' : t+1 ≠ 1 := by omega
    have h2' : t+1 ≠ 2 := by omega
    have h3' : t+1 ≠ 3 := by omega
    have h4' : t+1 ≠ 4 := by omega
    have h5 : ¬ t ≤ 2 := by omega
    simp only [tail, potential, if_neg h1, if_neg h2, if_neg h3,
      if_neg h4, if_neg h1', if_neg h2', if_neg h3', if_neg h4',
      if_neg h5, show t+1-1=t by omega]
    have hp : (1/2 : ℚ)^t = (1/2 : ℚ)^(t-1)*(1/2) := by
      rw [← pow_succ, show t-1+1=t by omega]
    rw [hp]
    ring

lemma sum_tail (t n : ℕ) (ht : 1 ≤ t) :
    (∑ i ∈ range n, (1/2 : ℚ)^(t+i)*potential (t+i)) + tail (t+n) = tail t := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ]
      have h := tail_step (t+n) (by omega)
      rw [show t+n.succ=t+n+1 by omega]
      linarith only [h, ih]

lemma tail_antitone (t u : ℕ) (ht : 1 ≤ t) (htu : t ≤ u) :
    tail u ≤ tail t := by
  have h := sum_tail t (u-t) ht
  rw [show t+(u-t)=u by omega] at h
  have hn : 0 ≤ ∑ i ∈ range (u-t), (1/2 : ℚ)^(t+i)*potential (t+i) := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (by positivity) (le_trans (by norm_num) (potential_lower _))
  linarith only [h, hn]

/-- For either bit, every positive-to-positive row has a weighted
budget at most (8/9) times the independent zero-boundary prefix gain. -/
theorem bit_tail_budget (a b t : ℕ) (ha : 1 ≤ a) (hb : b ≤ 1)
    (ht : 1 ≤ t) (hgate : a ≤ 2*t+b) :
    tail t ≤ (8/9 : ℚ)*(3/2 : ℚ)^b*potential a := by
  interval_cases b
  · by_cases h2 : a ≤ 2
    · have h := tail_antitone 1 t (by omega) ht
      norm_num [tail, potential, h2] at h ⊢
      linarith
    · by_cases h4 : a ≤ 4
      · have h := tail_antitone 2 t (by omega) (by omega)
        interval_cases a <;> norm_num [tail, potential] at h ⊢ <;> linarith
      · have h := tail_antitone 3 t (by omega) (by omega)
        have ha3 : a ≠ 3 := by omega
        have ha4 : a ≠ 4 := by omega
        norm_num [tail, potential, h2, ha3, ha4] at h ⊢
        linarith
  · by_cases h3 : a ≤ 3
    · have h := tail_antitone 1 t (by omega) ht
      interval_cases a <;> norm_num [tail, potential] at h ⊢ <;> linarith
    · have h := tail_antitone 2 t (by omega) (by omega)
      have hpot := potential_lower a
      norm_num [tail] at h ⊢
      linarith only [h, hpot]

/-- This is the actual truncated weighted row budget, not merely the
untruncated geometric estimate. The first admissible positive lag is
t; n is an arbitrary number of available terms. -/
theorem finite_bit_row_budget (a b t n : ℕ) (ha : 1 ≤ a) (hb : b ≤ 1)
    (ht : 1 ≤ t) (hgate : a ≤ 2*t+b) :
    (∑ i ∈ range n, (1/2 : ℚ)^(t+i)*potential (t+i)) ≤
      (8/9 : ℚ)*(3/2 : ℚ)^b*potential a := by
  have h := sum_tail t n ht
  have hn := tail_nonneg (t+n)
  exact (show (∑ i ∈ range n, (1/2 : ℚ)^(t+i)*potential (t+i)) ≤ tail t by
    linarith only [h, hn]).trans (bit_tail_budget a b t ha hb ht hgate)

/-- Normalized power-concavity slack, with both neighbor ratios. -/
def capSlack (p u v : ℝ) : ℝ := p+1-u-(1+(p-1)*u)*v

/-- The cap replacement does not require a separate mixed-PC premise.
This identity accounts for the full mass-weighted cross term. -/
theorem cap_mixture_identity (p w uA uB vA vB : ℝ) :
    capSlack p (w*uA+(1-w)*uB) (w*vA+(1-w)*vB) =
      w*capSlack p uA vA + (1-w)*capSlack p uB vB +
        (p-1)*w*(1-w)*(uA-uB)*(vA-vB) := by
  unfold capSlack
  ring

#print axioms tail_step
#print axioms finite_bit_row_budget
#print axioms cap_mixture_identity

end Swarm.BBFM7.BinaryPrefixContraction
