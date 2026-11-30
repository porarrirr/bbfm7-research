import BBFM.Binary.LogConcavity.PowerConcavityPolynomial
import BBFM.Binary.LogConcavity.RealificationBridge
import BBFM.Binary.LogConcavity.PowerConcavityReflection
import BBFM.Binary.Positivity

open Polynomial Finset BinaryResearch BinaryShape

namespace Swarm.BBFM7.ReverseBernoulli
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

/-- The explicit rational upper bound for the positive root of the
quotient's power-defect quadratic. -/
def envelope (p x y : ℝ) : ℝ :=
  x*y/(x+y) + x*y*(x-y)^2 / ((p-2)*(x+y)^3)

/-- Reverse Bernoulli at one triple: the two adjacent coefficients of the
smoothed sequence determine a sufficient lower bound on the quotient. -/
theorem pc_of_envelope (p x y s : ℝ)
    (hp : 2 < p) (hx : 0 < x) (hy : 0 ≤ y)
    (hs : envelope p x y ≤ s) :
    BinaryPowerConcavity.PC p (x-s) s (y-s) := by
  let h := x*y/(x+y)
  let d := x*y*(x-y)^2 / ((p-2)*(x+y)^3)
  have hxy : 0 < x+y := by linarith
  have hp2 : 0 < p-2 := by linarith
  have hh0 : 0 ≤ h := by dsimp [h]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hh : h*(x+y) = x*y := by
    dsimp [h]
    field_simp [ne_of_gt hxy]
  have hd : (p-2)*(x+y)*d = x*y-4*h^2 := by
    dsimp [d,h]
    field_simp [ne_of_gt hxy,ne_of_gt hp2]
    ring_nf
  change h+d ≤ s at hs
  have hsh : h ≤ s := by linarith
  have hsn : 0 ≤ s := hh0.trans hsh
  have hsquare : 0 ≤ s^2-h^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsh) (add_nonneg hsn hh0)]
  have hprod : 0 ≤ (p-2)*(x+y)*(s-h-d) :=
    mul_nonneg (mul_nonneg hp2.le hxy.le) (by linarith)
  have he :
      4*s^2+(p-2)*(x+y)*s-(p-1)*x*y =
        4*(s^2-h^2)+(p-2)*(x+y)*(s-h-d) := by
    linear_combination (p-2)*hh + hd
  unfold BinaryPowerConcavity.PC
  nlinarith only [he,hsquare,hprod]

/-- One step to the left, with zero padding. -/
def back (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => f k

def diff (f : ℕ → ℝ) (k : ℕ) : ℝ := f k-back f k

def variation (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), |diff (diff f) j|

def rem (e d : ℕ → ℝ) (k : ℕ) : ℝ :=
  4*e k-2*d k-diff d k

/-- A second-difference estimate for the inverse of Bernoulli smoothing.
Unlike monotonicity of the forcing sequence, this allows decreasing sections. -/
theorem remainder_bound (e d : ℕ → ℝ)
    (h : ∀ j, e j+back e j=d j) (k : ℕ) :
    |rem e d k| ≤ variation d k := by
  induction k with
  | zero =>
    have h0 : e 0 = d 0 := by simpa [back] using h 0
    have hr : rem e d 0 = d 0 := by
      simp only [rem,diff,back,h0]
      ring
    rw [hr]
    simp [variation,diff,back]
  | succ k ih =>
    have hh := h (k+1)
    simp only [back] at hh
    have hr : rem e d (k+1)+rem e d k=diff (diff d) (k+1) := by
      simp only [rem,diff,back]
      linarith only [hh]
    have he : rem e d (k+1)=diff (diff d) (k+1)-rem e d k := by
      linarith only [hr]
    rw [he,sub_eq_add_neg]
    calc
      _ ≤ |diff (diff d) (k+1)|+|-rem e d k| := abs_add_le _ _
      _ = |diff (diff d) (k+1)|+|rem e d k| := by rw [abs_neg]
      _ ≤ |diff (diff d) (k+1)|+variation d k := add_le_add_right ih _
      _ = variation d (k+1) := by
        unfold variation
        rw [Finset.sum_range_succ (fun x => |diff (diff d) x|) (k+1)]
        ring

theorem error_nonnegative_of_variation (e d : ℕ → ℝ)
    (h : ∀ j, e j+back e j=d j) (k : ℕ)
    (hv : variation d k ≤ 2*d k+diff d k) : 0 ≤ e k := by
  have hl := (abs_le.mp (remainder_bound e d h k)).1
  unfold rem at hl
  linarith only [hl,hv]

def envSeq (p : ℝ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  envelope p (r k) (r (k+1))

/-- The forcing sequence depends only on the input r, not on its unknown
Bernoulli quotient s. -/
def gap (p : ℝ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  r k-envSeq p r k-back (envSeq p r) k

/-- A sufficient condition on the known input coefficients alone for
power-concavity of the Bernoulli quotient at an arbitrary index. -/
theorem quotient_pc_of_variation (p : ℝ) (r s : ℕ → ℝ)
    (h : ∀ j, s j+back s j=r j) (k : ℕ)
    (hp : 2 < p) (hx : 0 < r k) (hy : 0 ≤ r (k+1))
    (hv : variation (gap p r) k ≤ 2*gap p r k+diff (gap p r) k) :
    BinaryPowerConcavity.PC p (back s k) (s k) (s (k+1)) := by
  let e : ℕ → ℝ := fun j => s j-envSeq p r j
  have he : ∀ j, e j+back e j=gap p r j := by
    intro j
    have hh := h j
    cases j with
    | zero =>
      simp only [e,back,gap] at hh ⊢
      linarith only [hh]
    | succ j =>
      simp only [e,back,gap] at hh ⊢
      linarith only [hh]
  have hb := error_nonnegative_of_variation e (gap p r) he k hv
  change 0 ≤ s k-envelope p (r k) (r (k+1)) at hb
  have hpc := pc_of_envelope p (r k) (r (k+1)) (s k) hp hx hy (by linarith only [hb])
  have ha : back s k=r k-s k := by linarith only [h k]
  have hc : s (k+1)=r (k+1)-s k := by
    have hh := h (k+1)
    simp only [back] at hh
    linarith only [hh]
  rw [ha,hc]
  exact hpc

lemma back_coeff (Q : ℤ[X]) (k : ℕ) :
    back (fun j => (Q.coeff j : ℝ)) k =
      (intCoeff Q ((k : ℤ)-1) : ℝ) := by
  cases k with
  | zero => norm_num [back,intCoeff]
  | succ k =>
    rw [show ((k+1 : ℕ) : ℤ)-1=(k : ℤ) by omega,intCoeff_nat]
    rfl

def polyGap (p : ℤ) (P : ℤ[X]) : ℕ → ℝ :=
  gap (p : ℝ) (fun j => (P.coeff j : ℝ))

def VariationBudget (p : ℤ) (P : ℤ[X]) (k : ℕ) : Prop :=
  variation (polyGap p P) k ≤ 2*polyGap p P k+diff (polyGap p P) k

theorem polynomial_quotient_pc_at (p : ℤ) (P Q : ℤ[X])
    (hf : (1+X)*Q=P) (k : ℕ) (hp : 2 < p)
    (hx : 0 < P.coeff k) (hy : 0 ≤ P.coeff (k+1))
    (hv : VariationBudget p P k) :
    PowerConcaveAt p (intCoeff Q ((k : ℤ)-1)) (intCoeff Q k)
      (intCoeff Q ((k : ℤ)+1)) := by
  have hrel : ∀ j : ℕ, (Q.coeff j : ℝ)+back (fun i => (Q.coeff i : ℝ)) j =
      (P.coeff j : ℝ) := by
    intro j
    have hh := BinaryPowerClosure.intCoeff_bernoulli Q (j : ℤ)
    rw [hf,BinaryPowerClosure.bernoulli,intCoeff_nat,intCoeff_nat] at hh
    rw [back_coeff Q j]
    exact_mod_cast (show Q.coeff j+intCoeff Q ((j : ℤ)-1)=P.coeff j by
      linarith only [hh])
  have hpc := quotient_pc_of_variation (p : ℝ)
    (fun j => (P.coeff j : ℝ)) (fun j => (Q.coeff j : ℝ)) hrel k
    (by exact_mod_cast hp) (by exact_mod_cast hx) (by exact_mod_cast hy) hv
  apply BinaryRealification.real_pc_to_integer
  rw [← back_coeff Q k,intCoeff_nat,
    show (k : ℤ)+1=((k+1 : ℕ) : ℤ) by omega,intCoeff_nat]
  exact hpc

/-- Reflection does not need adjacent unimodality as an extra assumption. -/
theorem pc_of_lower_symmetric (p : ℤ) (Q : ℤ[X]) (D : ℕ)
    (hsup : ∀ k, D<k → Q.coeff k=0)
    (hsym : ∀ k, k≤D → Q.coeff k=Q.coeff (D-k))
    (hlower : ∀ k : ℕ, 2*k≤D →
      PowerConcaveAt p (intCoeff Q ((k : ℤ)-1)) (intCoeff Q k)
        (intCoeff Q ((k : ℤ)+1))) :
    PowerConcave p Q := by
  have hneg (z : ℤ) (hz : z<0) :
      PowerConcaveAt p (intCoeff Q (z-1)) (intCoeff Q z) (intCoeff Q (z+1)) := by
    have ha : intCoeff Q (z-1)=0 := by exact if_neg (by omega)
    have hb : intCoeff Q z=0 := by exact if_neg (by omega)
    rw [ha,hb]
    simp [PowerConcaveAt]
  have hr := intCoeff_reflection Q D hsup hsym
  intro z
  by_cases hz : z<0
  · exact hneg z hz
  by_cases hhalf : 2*z≤D
  · have he : (z.toNat : ℤ)=z := by omega
    simpa only [he] using hlower z.toNat (by omega)
  · have href : PowerConcaveAt p
        (intCoeff Q ((D : ℤ)-z-1)) (intCoeff Q ((D : ℤ)-z))
        (intCoeff Q ((D : ℤ)-z+1)) := by
      by_cases hdz : (D : ℤ)-z<0
      · exact hneg _ hdz
      · have he : (((D : ℤ)-z).toNat : ℤ)=(D : ℤ)-z := by omega
        simpa only [he] using hlower ((D : ℤ)-z).toNat (by omega)
    have he1 : (D : ℤ)-z-1=(D : ℤ)-(z+1) := by ring
    have he2 : (D : ℤ)-z+1=(D : ℤ)-(z-1) := by ring
    rw [he1,he2,hr,hr,hr] at href
    exact (powerConcaveAt_reverse p _ _ _).mpr href

/-- Source-specific reduction of the entire second-quotient PC obligation.
Only the stated variation budget uses the actual residual's curvature;
the quotient needs no assumed adjacent monotonicity or PC. -/
theorem residual_quotient_pc_of_variation (m : ℕ) (hm : 5≤m)
    (p : ℤ) (hp : 2<p) (Q : ℤ[X])
    (hf : (1+X)*Q=residual (2*m))
    (hsup : ∀ k, 2*center (2*m)-2<k → Q.coeff k=0)
    (hsym : ∀ k, k≤2*center (2*m)-2 →
      Q.coeff k=Q.coeff (2*center (2*m)-2-k))
    (hv : ∀ k, 2*k≤2*center (2*m)-2 →
      VariationBudget p (residual (2*m)) k) :
    PowerConcave p Q := by
  have hc : 0<center (2*m) := by rw [center_double]; omega
  apply pc_of_lower_symmetric p Q (2*center (2*m)-2) hsup hsym
  intro k hk
  exact polynomial_quotient_pc_at p _ Q hf k hp
    (residual_coeff_pos_even m hm k (by omega))
    (residual_coeff_pos_even m hm (k+1) (by omega)).le (hv k hk)

/-- Reverse closure cannot follow solely from strict local PC, symmetry
and positivity. The input [5,9,9,5] has quotient [5,4,5]. -/
theorem positive_reverse_counterexample (p : ℤ) (hp : 1≤p) :
    PowerConcaveAt p 0 5 9 ∧ PowerConcaveAt p 5 9 9 ∧
    PowerConcaveAt p 9 9 5 ∧ PowerConcaveAt p 9 5 0 ∧
    ¬ PowerConcaveAt p 5 4 5 := by
  simp only [PowerConcaveAt]
  norm_num <;> omega

end
end Swarm.BBFM7.ReverseBernoulli
