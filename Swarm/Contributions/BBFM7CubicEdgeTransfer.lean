import Swarm.Contributions.BBFM7UniformMomentMargin
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Polynomial BinaryResearch

namespace Swarm.BBFM7.BinomialMoments

/-- Normalized moment LC supplies a uniform strict factor for ordinary moments. -/
theorem binomialMoment_margin (m r : ℕ) (w : ℕ → ℚ)
    (hr : r+2 ≤ m) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    ((r : ℚ)+3) * binomialMoment m r w * binomialMoment m (r+2) w ≤
      ((r : ℚ)+2) * (binomialMoment m (r+1) w)^2 := by
  let a := chooseQ (m+1) (r+1)
  let b := chooseQ (m+1) (r+2)
  let c := chooseQ (m+1) (r+3)
  let x := binomialMoment m r w
  let y := binomialMoment m (r+1) w
  let z := binomialMoment m (r+2) w
  have ha : 0 < a := by
    dsimp [a, chooseQ]
    exact_mod_cast Nat.choose_pos (by omega : r+1 ≤ m+1)
  have hb : 0 < b := by
    dsimp [b, chooseQ]
    exact_mod_cast Nat.choose_pos (by omega : r+2 ≤ m+1)
  have hc : 0 < c := by
    dsimp [c, chooseQ]
    exact_mod_cast Nat.choose_pos (by omega : r+3 ≤ m+1)
  have hn : (x/a)*(z/c) ≤ (y/b)^2 :=
    normalizedMoment_logconcave m r w hr hw hw0
  rw [div_mul_div_comm, div_pow] at hn
  have hcross := (div_le_div_iff₀ (mul_pos ha hc) (pow_pos hb 2)).mp hn
  have h1 : b*((r : ℚ)+2) = a*((m : ℚ)-r) := by
    have h := choose_step_cast (m+1) (r+1) (by omega)
    push_cast at h
    dsimp [a, b, chooseQ]
    nlinarith only [h]
  have h2 : c*((r : ℚ)+3) = b*((m : ℚ)-r-1) := by
    have h := choose_step_cast (m+1) (r+2) (by omega)
    push_cast at h
    dsimp [b, c, chooseQ]
    nlinarith only [h]
  have hchoose : ((r : ℚ)+3)*a*c ≤ ((r : ℚ)+2)*b^2 := by
    have h1' := congrArg (fun q : ℚ => q*b) h1
    have h2' := congrArg (fun q : ℚ => q*a) h2
    nlinarith only [h1', h2', mul_nonneg ha.le hb.le]
  have hm1 := mul_le_mul_of_nonneg_right hcross
    (show 0 ≤ (r : ℚ)+3 by positivity)
  have hm2 := mul_le_mul_of_nonneg_right hchoose (sq_nonneg y)
  change ((r : ℚ)+3)*x*z ≤ ((r : ℚ)+2)*y^2
  by_contra! hbad
  have hbad' := mul_lt_mul_of_pos_right hbad (pow_pos hb 2)
  nlinarith only [hm1, hm2, hbad']

def scaledMoment (m r : ℕ) (w : ℕ → ℚ) : ℚ :=
  (2 : ℚ)^r * binomialMoment m r w

theorem scaledMoment_margin (m r : ℕ) (w : ℕ → ℚ)
    (hr : r+2 ≤ m) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    ((r : ℚ)+3) * scaledMoment m r w * scaledMoment m (r+2) w ≤
      ((r : ℚ)+2) * (scaledMoment m (r+1) w)^2 := by
  have h := binomialMoment_margin m r w hr hw hw0
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*((2 : ℚ)^r)^2 by positivity)
  unfold scaledMoment
  rw [show r+2=r+1+1 by omega]
  simp only [pow_succ]
  nlinarith only [hm]

theorem scaledMoment_nonneg (m r : ℕ) (w : ℕ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ scaledMoment m r w :=
  mul_nonneg (by positivity) (binomialMoment_nonneg m r w hw)

theorem scaledMoment_pos (m r : ℕ) (w : ℕ → ℚ) (hr : r ≤ m)
    (hw : ∀ j, 0 ≤ w j) (hm : 0 < w m) :
    0 < scaledMoment m r w := by
  have hchoose : 0 < chooseQ m r := by
    unfold chooseQ
    exact_mod_cast Nat.choose_pos hr
  have hsum : chooseQ m r * w m ≤ binomialMoment m r w := by
    unfold binomialMoment
    exact Finset.single_le_sum (s := range (m + 1))
      (f := fun j => chooseQ j r * w j)
      (fun i _ => mul_nonneg (by unfold chooseQ; positivity) (hw i))
      (by simp)
  exact mul_pos (by positivity) ((mul_pos hchoose hm).trans_le hsum)

end Swarm.BBFM7.BinomialMoments

namespace Swarm.BBFM7.UniformEdge

open Swarm.BBFM7.BinomialMoments

noncomputable def sourceWeight (j : ℕ) : ℚ := BinaryResearch.b j

noncomputable def sourceMoment (m r : ℕ) : ℚ := scaledMoment m r sourceWeight

noncomputable def sourceCoeff (m r : ℕ) : ℚ := (numB (2*m)).coeff r

lemma sourceWeight_mono : Monotone sourceWeight := by
  intro i j hij
  unfold sourceWeight
  exact_mod_cast b_mono hij

lemma sourceWeight_nonneg (j : ℕ) : 0 ≤ sourceWeight j := by
  unfold sourceWeight
  exact_mod_cast b_nonneg j

lemma sourceWeight_pos (j : ℕ) : 0 < sourceWeight j := by
  have h := b_mono (show 0 ≤ j by omega)
  rw [b_zero] at h
  unfold sourceWeight
  exact_mod_cast (show 0 < b j by omega)

lemma sourceCoeff_nonneg (m r : ℕ) : 0 ≤ sourceCoeff m r := by
  unfold sourceCoeff
  exact_mod_cast numB_nonneg (2*m) r

/-- The remaining coefficient comparison, stated separately from the margin. -/
def CubicEnvelope (m k : ℕ) : Prop :=
  ∀ r ≤ k+1,
    sourceMoment m r ≤ sourceCoeff m r ∧
      (1-3*((k+2 : ℕ) : ℚ)^2/(m : ℚ))*sourceCoeff m r ≤ sourceMoment m r

/-- Once the explicit source envelope is available, the strict LC inequality
holds throughout the cubic range, with no finite computation required. -/
theorem cubic_edge_of_envelope (m k : ℕ) (hk : 1 ≤ k)
    (hm : 8*(k+2)^3 ≤ m) (henv : CubicEnvelope m k) :
    (numB (2*m)).coeff (k-1) * (numB (2*m)).coeff (k+1) <
      ((numB (2*m)).coeff k)^2 := by
  let K : ℚ := (k+2 : ℕ)
  let t : ℚ := K^2/(m : ℚ)
  have hK : 1 ≤ K := by dsimp [K]; exact_mod_cast (show 1 ≤ k+2 by omega)
  have hm0 : 0 < m := by
    have hpos : 0 < 8*(k+2)^3 := by positivity
    omega
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm0
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hbudget : 8*K*t ≤ 1 := by
    have hm' : (8 : ℚ)*K^3 ≤ (m : ℚ) := by
      dsimp [K]
      exact_mod_cast hm
    dsimp [t]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hmQ).mpr
    nlinarith only [hm']
  have hqm := cubic_margin K t hK ht hbudget
  have hlarge : k+1 ≤ m := by
    have hpow : k+2 ≤ (k+2)^3 := by
      have hpos : 0 < (k+2)^2 := by positivity
      calc
        k+2 ≤ (k+2)*1 := by simp
        _ ≤ (k+2)*(k+2)^2 := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  have hmargin : sourceMoment m (k-1)*sourceMoment m (k+1) ≤
      (1-1/K)*(sourceMoment m k)^2 := by
    have hh := scaledMoment_margin m (k-1) sourceWeight (by omega)
      sourceWeight_mono (sourceWeight_nonneg 0)
    rw [show k-1+2=k+1 by omega, show k-1+1=k by omega,
      Nat.cast_sub hk] at hh
    change ((k : ℚ)-1+3)*sourceMoment m (k-1)*sourceMoment m (k+1) ≤
      ((k : ℚ)-1+2)*(sourceMoment m k)^2 at hh
    have hKpos : 0 < K := by linarith
    have hKval : K = (k : ℚ)+2 := by dsimp [K]; push_cast; ring
    have he : K*(1-1/K)=K-1 := by
      field_simp [ne_of_gt hKpos] <;> ring
    have he' := congrArg (fun a : ℚ => a*(sourceMoment m k)^2) he
    by_contra! hn
    have hn' := mul_lt_mul_of_pos_left hn hKpos
    nlinarith only [hh, hKval, he', hn']
  have hleft := henv (k-1) (by omega)
  have hmid := henv k (by omega)
  have hright := henv (k+1) (by omega)
  have hq : 1-3*t = 1-3*((k+2 : ℕ) : ℚ)^2/(m : ℚ) := by
    dsimp [t, K]
    ring
  have hA : (1-3*t)*sourceCoeff m (k-1) ≤ sourceMoment m (k-1) := by
    rw [hq]
    exact hleft.2
  have hC : (1-3*t)*sourceCoeff m (k+1) ≤ sourceMoment m (k+1) := by
    rw [hq]
    exact hright.2
  have h := strict_turan_of_bounds
    (sourceCoeff m (k-1)) (sourceCoeff m k) (sourceCoeff m (k+1))
    (sourceMoment m (k-1)) (sourceMoment m k) (sourceMoment m (k+1))
    (1-3*t) (1-1/K) hqm.1 hqm.2
    (sourceCoeff_nonneg _ _) (sourceCoeff_nonneg _ _)
    (scaledMoment_nonneg _ _ _ sourceWeight_nonneg)
    (scaledMoment_pos _ _ _ (by omega) sourceWeight_nonneg (sourceWeight_pos m))
    hmid.1 hA hC hmargin
  unfold sourceCoeff at h
  exact_mod_cast h

end Swarm.BBFM7.UniformEdge

#print axioms Swarm.BBFM7.UniformEdge.cubic_edge_of_envelope
