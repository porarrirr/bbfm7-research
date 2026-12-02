import Swarm.Contributions.BBFM7LiteralDyadicPaths
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The actual real-tilted path partition and its modulus reweighting.
The finite exponential tangent is summed over the literal constrained
dyadic recursion, rather than postulating independent lags or a
probability-space representation. -/

open Polynomial Finset BinaryResearch
open scoped BigOperators
open Swarm.BBFM7.LiteralDyadicPaths

namespace Swarm.BBFM7.LiteralAmplitude

noncomputable section

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-- Root-restricted mass, using the exact continuation from #180. -/
def rootMass (r : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _, _ => 1
  | d+1, m, lo, a, w =>
      layerMass (r w) (fun b => mass r d (m/2) b (2*w)) m lo a

theorem rootMass_zeroLo (r : ℕ → ℝ) (d m a w : ℕ) :
    rootMass r d m 0 a w = mass r d m a w := by
  cases d <;> rfl

theorem rootMass_nonneg (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m lo a w : ℕ) : 0 ≤ rootMass r d m lo a w := by
  cases d with
  | zero => simp [rootMass]
  | succ d =>
    rw [rootMass, layerMass]
    exact sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (hr w) _)
      (mass_nonneg r hr d (m/2) ((lo+j)/2) (2*w)))

theorem rootMass_pos (r : ℕ → ℝ) (hr : ∀ w, 0 < r w)
    (d m lo a w : ℕ) (hlo : lo ≤ a) : 0 < rootMass r d m lo a w := by
  induction d generalizing m lo a w with
  | zero => simp [rootMass]
  | succ d ih =>
    rw [rootMass, layerMass]
    have hmem : 0 ∈ range (a+1-lo) := mem_range.mpr (by omega)
    have h₀ : 0 < (r w)^(m-(lo+0)) * mass r d (m/2) ((lo+0)/2) (2*w) := by
      apply mul_pos (pow_pos (hr w) _)
      rw [← rootMass_zeroLo]
      exact ih (m/2) 0 ((lo+0)/2) (2*w) (Nat.zero_le _)
    apply h₀.trans_le
    exact single_le_sum (fun j _ => mul_nonneg (pow_nonneg (hr w).le (m-(lo+j)))
      (mass_nonneg r (fun v => (hr v).le) d (m/2) ((lo+j)/2) (2*w))) hmem

/-- Unnormalized expectation of the actual additive lag payoff.
The recursive summand uses the same continuation weight as rootMass. -/
def logMoment (r ell : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _, _ => 0
  | d+1, m, lo, a, w =>
    ∑ j ∈ range (a+1-lo), (r w)^(m-(lo+j)) *
      (((m-(lo+j):ℕ):ℝ)*ell w * mass r d (m/2) ((lo+j)/2) (2*w) +
        logMoment r ell d (m/2) 0 ((lo+j)/2) (2*w))

def reweight (r ell : ℕ → ℝ) (w : ℕ) : ℝ := r w * Real.exp (ell w)

/-- Finite exponential tangent: this is the actual weighted sum, including
the restricted root and arbitrary depth, not Jensen on a surrogate law. -/
theorem tangent (r ell : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m lo a w : ℕ) (u : ℝ) :
    (1-u)*rootMass r d m lo a w + logMoment r ell d m lo a w ≤
      Real.exp (-u)*rootMass (reweight r ell) d m lo a w := by
  induction d generalizing m lo a w u with
  | zero =>
    simp only [rootMass, logMoment, mul_one, add_zero]
    linarith only [Real.add_one_le_exp (-u)]
  | succ d ih =>
    simp only [rootMass, layerMass, logMoment]
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j _
    let n := m-(lo+j)
    let b := (lo+j)/2
    let c : ℝ := (n:ℝ)*ell w
    have hh := ih (m/2) 0 b (2*w) (u-c)
    simp only [rootMass_zeroLo] at hh
    change (1-u)*((r w)^n*mass r d (m/2) b (2*w)) +
      (r w)^n*(c*mass r d (m/2) b (2*w)+logMoment r ell d (m/2) 0 b (2*w))
      ≤ Real.exp (-u)*((reweight r ell w)^n*mass (reweight r ell) d (m/2) b (2*w))
    calc
      _ = (r w)^n*((1-(u-c))*mass r d (m/2) b (2*w)+
          logMoment r ell d (m/2) 0 b (2*w)) := by ring
      _ ≤ (r w)^n*(Real.exp (-(u-c))*mass (reweight r ell) d (m/2) b (2*w)) :=
        mul_le_mul_of_nonneg_left hh (pow_nonneg (hr w) _)
      _ = _ := by
        rw [reweight, mul_pow, ← Real.exp_nat_mul]
        have he : Real.exp (-(u-c)) = Real.exp (-u)*Real.exp ((n:ℝ)*ell w) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [c]
          ring
        rw [he]
        ring

/-- Exact finite Jensen inequality on the actual root-restricted partition. -/
theorem jensen (r ell : ℕ → ℝ) (hr : ∀ w, 0 < r w)
    (d m lo a w : ℕ) (hlo : lo ≤ a) :
    Real.exp (logMoment r ell d m lo a w / rootMass r d m lo a w) ≤
      rootMass (reweight r ell) d m lo a w / rootMass r d m lo a w := by
  let M := rootMass r d m lo a w
  let T := rootMass (reweight r ell) d m lo a w
  let L := logMoment r ell d m lo a w
  have hM : 0 < M := rootMass_pos r hr d m lo a w hlo
  have h := tangent r ell (fun v => (hr v).le) d m lo a w (L/M)
  change (1-L/M)*M+L ≤ Real.exp (-(L/M))*T at h
  have he : (1-L/M)*M+L = M := by
    field_simp [hM.ne']
    <;> ring
  rw [he] at h
  apply (le_div_iff₀ hM).2
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (L/M)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hh
  exact hh

/-- Deterministic lag charge upper bound, paying fictitious stages only
when the charge is positive. -/
def upperCharge (ell : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | d+1, m, w => (m:ℝ)*max 0 (ell w) + upperCharge ell d (m/2) (2*w)

theorem partition_upper (r ell : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m lo a w : ℕ) :
    rootMass (reweight r ell) d m lo a w ≤
      Real.exp (upperCharge ell d m w)*rootMass r d m lo a w := by
  induction d generalizing m lo a w with
  | zero => simp [rootMass, upperCharge]
  | succ d ih =>
    simp only [rootMass, layerMass, upperCharge, mul_sum]
    apply sum_le_sum
    intro j _
    let n := m-(lo+j)
    let b := (lo+j)/2
    have hn : (n:ℝ) ≤ m := by exact_mod_cast (Nat.sub_le m (lo+j))
    have hc : (n:ℝ)*ell w ≤ (m:ℝ)*max 0 (ell w) := by
      calc
        _ ≤ (n:ℝ)*max 0 (ell w) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (le_max_left _ _)
    have hh := ih (m/2) 0 b (2*w)
    simp only [rootMass_zeroLo] at hh
    change (reweight r ell w)^n*mass (reweight r ell) d (m/2) b (2*w) ≤ _
    calc
      _ ≤ (reweight r ell w)^n*(Real.exp (upperCharge ell d (m/2) (2*w))*
          mass r d (m/2) b (2*w)) := by
        apply mul_le_mul_of_nonneg_left hh
        exact pow_nonneg (mul_nonneg (hr w) (Real.exp_pos _).le) _
      _ = (Real.exp ((n:ℝ)*ell w + upperCharge ell d (m/2) (2*w)))*
          ((r w)^n*mass r d (m/2) b (2*w)) := by
        rw [reweight, mul_pow, ← Real.exp_nat_mul, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith only [hc]))
        (mul_nonneg (pow_nonneg (hr w) _) (mass_nonneg r hr d (m/2) b (2*w)))

/-- The exact modulus or real partition with q unit factors deleted.
The suffix is a positive path-weight sum, NOT the norm of a sum. -/
def rootWeight (A B : ℕ → ℝ) (d m lo a w q : ℕ) : ℝ :=
    ∑ j ∈ range (a+1-lo), (A w)^(2*(lo+j)-q)*(B w)^(m-(lo+j)) *
      weightedPaths A B d (m/2) ((lo+j)/2) (2*w)

def rootBase (A : ℕ → ℝ) (d m w q : ℕ) : ℝ :=
  (A w)^(2*m-q)*weightedBase A d (m/2) (2*w)

private theorem base_pos (A : ℕ → ℝ) (hA : ∀ w, 0 < A w)
    (d m w : ℕ) : 0 < weightedBase A d m w := by
  induction d generalizing m w with
  | zero => simp [weightedBase]
  | succ d ih =>
    rw [weightedBase]
    exact mul_pos (pow_pos (hA w) _) (ih (m/2) (2*w))

theorem rootBase_pos (A : ℕ → ℝ) (hA : ∀ w, 0 < A w)
    (d m w q : ℕ) : 0 < rootBase A d m w q :=
  mul_pos (pow_pos (hA w) _) (base_pos A hA d (m/2) (2*w))

private theorem root_factor (A B : ℝ) (hA : A ≠ 0) (m j q : ℕ)
    (hj : j ≤ m) (hq : q ≤ 2*j) :
    A^(2*j-q)*B^(m-j) = A^(2*m-q)*(B/A^2)^(m-j) := by
  rw [show 2*m-q=(2*j-q)+2*(m-j) by omega, pow_add A,
    div_pow, pow_mul A 2 (m-j)]
  have hD : (A^2)^(m-j) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hA)
  field_simp [hD, hA]

/-- q=0,1,2 share the same literal cutoff distribution after deletion. -/
theorem rootWeight_factor (A B : ℕ → ℝ) (hA : ∀ w, A w ≠ 0)
    (d m lo a w q : ℕ) (ha : a ≤ m) (hq : q ≤ 2*lo) :
    rootWeight A B d m lo a w q =
      rootBase A d m w q * rootMass (factorRatio A B) (d+1) m lo a w := by
  unfold rootWeight rootBase rootMass layerMass
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjm : lo+j ≤ m := by have := mem_range.mp hj; omega
  rw [weighted_paths_factor A B hA d (m/2) ((lo+j)/2) (2*w) (by omega),
    root_factor (A w) (B w) (hA w) m (lo+j) q hjm (by omega)]
  unfold factorRatio
  ring

def realA (z : ℝ) (w : ℕ) : ℝ := 1+z^w
def realB (z : ℝ) (w : ℕ) : ℝ := 1+z^(2*w)

private theorem real_suffix (z : ℝ) (d m a w : ℕ) :
    weightedPaths (realA z) (realB z) d m a w = evalR z (paths d m a w) := by
  induction d generalizing m a w with
  | zero => simp [weightedPaths, paths]
  | succ d ih =>
    simp only [weightedPaths, paths, map_sum, map_mul, map_pow, map_add, map_one,
      realA, realB]
    have hx : evalR z (Polynomial.X : ℤ[X]) = z := Polynomial.eval₂_X _ _
    simp only [hx]
    apply sum_congr rfl
    intro j _
    rw [ih (m/2) (j/2) (2*w)]

/-- The exact real normalization is the actual polynomial of the root
family, not a surrogate generating function. -/
theorem real_root (z : ℝ) (d m lo a w q : ℕ) :
    rootWeight (realA z) (realB z) d m lo a w q =
      evalR z (∑ j ∈ range (a+1-lo),
        (1+Polynomial.X^w)^(2*(lo+j)-q)*(1+Polynomial.X^(2*w))^(m-(lo+j)) *
          paths d (m/2) ((lo+j)/2) (2*w)) := by
  simp only [rootWeight, map_sum, map_mul, map_pow, map_add, map_one, realA, realB]
  have hx : evalR z (Polynomial.X : ℤ[X]) = z := Polynomial.eval₂_X _ _
  simp only [hx]
  apply sum_congr rfl
  intro j _
  rw [real_suffix]

/-- The exact log-ratio reweighting in the actual partition. -/
def logRatio (r R : ℕ → ℝ) (w : ℕ) : ℝ := Real.log (R w/r w)

theorem ratio_reweight (r R : ℕ → ℝ) (hr : ∀ w, 0 < r w)
    (hR : ∀ w, 0 < R w) : reweight r (logRatio r R) = R := by
  funext w
  rw [reweight, logRatio, Real.exp_log (div_pos (hR w) (hr w))]
  field_simp [(hr w).ne'] <;> ring

private theorem factorRatio_pos (A B : ℕ → ℝ) (hA : ∀ w, 0 < A w)
    (hB : ∀ w, 0 < B w) (w : ℕ) : 0 < factorRatio A B w :=
  div_pos (hB w) (pow_pos (hA w) _)

/-- Two bounds on the exact path-amplitude expectation. The lower is
Jensen with the actual signed log-ratio moment; the upper is the
deterministic all-level max. Root q deletion is already included. -/
theorem actual_amplitude_bounds (A B C D : ℕ → ℝ)
    (hA : ∀ w, 0 < A w) (hB : ∀ w, 0 < B w)
    (hC : ∀ w, 0 < C w) (hD : ∀ w, 0 < D w)
    (d m lo a w q : ℕ) (hlo : lo ≤ a) (ha : a ≤ m) (hq : q ≤ 2*lo) :
    let r := factorRatio A B
    let R := factorRatio C D
    let ell := logRatio r R
    let b := rootBase C d m w q / rootBase A d m w q
    b*Real.exp (logMoment r ell (d+1) m lo a w / rootMass r (d+1) m lo a w)
      ≤ rootWeight C D d m lo a w q / rootWeight A B d m lo a w q ∧
    rootWeight C D d m lo a w q / rootWeight A B d m lo a w q
      ≤ b*Real.exp (upperCharge ell (d+1) m w) := by
  dsimp only
  let r := factorRatio A B
  let R := factorRatio C D
  let ell := logRatio r R
  have hr := factorRatio_pos A B hA hB
  have hR := factorRatio_pos C D hC hD
  have hM := rootMass_pos r hr (d+1) m lo a w hlo
  have hBA := rootBase_pos A hA d m w q
  have hBC := rootBase_pos C hC d m w q
  have hrew : reweight r ell = R := ratio_reweight r R hr hR
  have hj := jensen r ell hr (d+1) m lo a w hlo
  rw [hrew] at hj
  have hu := partition_upper r ell (fun v => (hr v).le) (d+1) m lo a w
  rw [hrew] at hu
  have hu' : rootMass R (d+1) m lo a w / rootMass r (d+1) m lo a w ≤
      Real.exp (upperCharge ell (d+1) m w) := (div_le_iff₀ hM).2 hu
  rw [rootWeight_factor A B (fun v => (hA v).ne') d m lo a w q ha hq,
    rootWeight_factor C D (fun v => (hC v).ne') d m lo a w q ha hq]
  have hsplit : (rootBase C d m w q * rootMass R (d+1) m lo a w) /
      (rootBase A d m w q * rootMass r (d+1) m lo a w) =
        (rootBase C d m w q/rootBase A d m w q) *
          (rootMass R (d+1) m lo a w/rootMass r (d+1) m lo a w) := by
    field_simp [hBA.ne', hM.ne'] <;> ring
  change _ ≤ (rootBase C d m w q*rootMass R (d+1) m lo a w)/
    (rootBase A d m w q*rootMass r (d+1) m lo a w) ∧
    (rootBase C d m w q*rootMass R (d+1) m lo a w)/
    (rootBase A d m w q*rootMass r (d+1) m lo a w) ≤ _
  rw [hsplit]
  exact ⟨mul_le_mul_of_nonneg_left hj (div_nonneg hBC.le hBA.le),
    mul_le_mul_of_nonneg_left hu' (div_nonneg hBC.le hBA.le)⟩

/-- Pointwise lower log-charge bounds can be substituted inside the
actual Jensen expectation, without changing its real-tilted weights. -/
theorem logMoment_mono (r ell eta : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (hle : ∀ w, ell w ≤ eta w) (d m lo a w : ℕ) :
    logMoment r ell d m lo a w ≤ logMoment r eta d m lo a w := by
  induction d generalizing m lo a w with
  | zero => simp [logMoment]
  | succ d ih =>
    simp only [logMoment]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hr w) _)
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (mass_nonneg r hr d (m/2) ((lo+j)/2) (2*w))
      exact mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    · exact ih (m/2) 0 ((lo+j)/2) (2*w)

private theorem norm_power_le_one (t : ℂ) (ht : ‖t‖ ≤ 1) (n : ℕ) :
    ‖t‖^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      _ ≤ 1*‖t‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg t)
      _ ≤ 1 := by simpa only [one_mul] using ht

private theorem complex_factor_pos (t : ℂ) (ht : ‖t‖ < 1) (w : ℕ) :
    0 < ‖1+t^w‖ := by
  apply norm_pos_iff.mpr
  cases w with
  | zero => norm_num
  | succ n =>
    have hlt : ‖t^(n+1)‖ < 1 := by
      rw [norm_pow, pow_succ]
      exact (mul_le_mul_of_nonneg_right
        (norm_power_le_one t ht.le n) (norm_nonneg t)).trans_lt
          (by simpa only [one_mul] using ht)
    intro h
    have he : t^(n+1) = -(1:ℂ) := by linear_combination h
    rw [he, norm_neg, norm_one] at hlt
    exact (lt_irrefl (1:ℝ)) hlt

/-- No factor positivity oracle is needed at an interior complex tilt.
The denominator and numerator are the real and modulus partitions of
the SAME actual dyadic paths, including the root restriction. -/
theorem literal_amplitude_bounds (t : ℂ) (ht : ‖t‖ < 1)
    (d m lo a w q : ℕ) (hlo : lo ≤ a) (ha : a ≤ m) (hq : q ≤ 2*lo) :
    let A := realA ‖t‖
    let B := realB ‖t‖
    let C := complexA t
    let D := complexB t
    let r := factorRatio A B
    let R := factorRatio C D
    let ell := logRatio r R
    let b := rootBase C d m w q / rootBase A d m w q
    b*Real.exp (logMoment r ell (d+1) m lo a w / rootMass r (d+1) m lo a w)
      ≤ rootWeight C D d m lo a w q / rootWeight A B d m lo a w q ∧
    rootWeight C D d m lo a w q / rootWeight A B d m lo a w q
      ≤ b*Real.exp (upperCharge ell (d+1) m w) := by
  exact actual_amplitude_bounds (realA ‖t‖) (realB ‖t‖) (complexA t) (complexB t)
    (fun v => by unfold realA; positivity)
    (fun v => by unfold realB; positivity)
    (fun v => complex_factor_pos t ht v)
    (fun v => complex_factor_pos t ht (2*v)) d m lo a w q hlo ha hq

/-- Exact protected-source normalizer for the all-path amplitude. -/
theorem literal_source_weight (z : ℝ) (d m : ℕ) (hd : m < 2^(d+1)) :
    rootWeight (realA z) (realB z) d m 0 m 1 0 = evalR z (numB (2*m)) := by
  rw [real_root, ← paths_eq_numB (d+1) m hd]
  simp only [paths, Nat.sub_zero, Nat.zero_add]

/-- Exact positive-core normalizer for the deleted-root amplitude. -/
theorem literal_core_weight (z : ℝ) (d m : ℕ) :
    rootWeight (realA z) (realB z) d m 1 m 1 2 = evalR z (rootCore d m) := by
  rw [real_root]
  congr 1
  unfold rootCore
  simp only [Nat.add_sub_cancel, pow_one, Nat.mul_one]
  apply sum_congr rfl
  intro j _
  rw [show 2*(1+j)-2=2*j by omega, show 1+j=j+1 by omega]

end

#print axioms rootMass_pos
#print axioms tangent
#print axioms jensen
#print axioms partition_upper
#print axioms rootWeight_factor
#print axioms real_root
#print axioms actual_amplitude_bounds
#print axioms logMoment_mono
#print axioms literal_amplitude_bounds
#print axioms literal_source_weight
#print axioms literal_core_weight

end Swarm.BBFM7.LiteralAmplitude
