import Swarm.Contributions.BBFM7MassNormalization
import Swarm.Contributions.BBFM7CentralAndGeomPC
import BBFM.Binary.UniformProducts

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7CentralAndGeomPC

set_option linter.unnecessarySeqFocus false

namespace Swarm.BBFM7.ResidualCentralBlocks

lemma curvature_bernoulli (P : ℤ[X]) (z : ℤ) :
    curvature ((1+X)*P) z = curvature P z + curvature P (z-1) := by
  simp only [curvature, intCoeff_one_add_X_mul]
  rw [show z+1-1=z by ring]
  ring

/-- A centered odd binomial mask inherits the even-mask central band. -/
theorem odd_mask_curvature (Q : ℤ[X]) (d t u : ℕ)
    (hQ : HasShape Q (2*d)) (h : 8*(u+1)^2 ≤ t+1) :
    0 ≤ curvature ((1+X)^(2*t+1)*Q) ((d:ℤ)+t-u) := by
  have hc : (8:ℤ)*((u:ℤ)+1)^2 ≤ (t:ℤ)+1 := by exact_mod_cast h
  have hu : (0:ℤ) ≤ u := by positivity
  have h1 : 2*(2*(u:ℤ)-1)^2 ≤ (t:ℤ)+1 := by
    nlinarith only [hc, hu]
  have h2 : 2*(2*((u+1:ℕ):ℤ)-1)^2 ≤ (t:ℤ)+1 := by
    push_cast
    nlinarith only [hc, hu]
  have e1 := binomial_central_concavity Q d t u hQ (Or.inr h1)
  have e2 := binomial_central_concavity Q d t (u+1) hQ (Or.inr h2)
  push_cast at e1 e2
  rw [pow_succ', mul_assoc, curvature_bernoulli]
  have he : (d:ℤ)+t-u-1=(d:ℤ)+t-((u:ℤ)+1) := by ring
  rw [he]
  exact add_nonneg e1 e2

lemma jump_uniform (m : ℕ) :
    (1+X : ℤ[X])*jump m = uniform (2*jumpLength m) := by
  rw [jump_geometric]
  have hgeom : (∑ r ∈ range (jumpLength m), (X : ℤ[X])^(2*r)) =
      (uniform (jumpLength m)).comp (X^2) := by
    simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]
  rw [hgeom, uniform_double]

noncomputable def maskedBlock (m i r : ℕ) : ℤ[X] :=
  tailFactor m i * (1+X)^r * (numB i).comp (X^2)

lemma maskedBlock_base (i r : ℕ) :
    maskedBlock i i r = (1+X)^r * (numB i).comp (X^2) := by
  simp [maskedBlock, tailFactor_self]

lemma maskedBlock_step (m i r : ℕ) (hi : i ≤ m) (hr : 1 ≤ r) :
    maskedBlock (m+1) i r = maskedBlock m i (r-1) * uniform (2*jumpLength m) := by
  unfold maskedBlock
  rw [tailFactor_top_step m i hi, ← jump_uniform]
  have he : (1+X : ℤ[X])^r = (1+X)^(r-1)*(1+X) := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [he]
  ring

lemma maskedBlock_degree_lower (m i : ℕ) (hi : i ≤ m) :
    i ≤ center (2*m) := by
  have h := center_double m
  omega

/-- There are enough binomial factors to pair every jump and smooth
the remaining parity gap.  The shape has the exact center. -/
theorem maskedBlock_shape (m i : ℕ) (hi : 2 ≤ i) (him : i ≤ m) :
    ∀ r : ℕ, m-i+1 ≤ r →
      HasShape (maskedBlock m i r) (2*center (2*m)+r-2*i) ∧
        0 < (maskedBlock m i r).coeff 0 := by
  induction m, him using Nat.le_induction with
  | base =>
    intro r hr
    rw [maskedBlock_base]
    have hc := center_double i
    have hs := binomial_comp_square_shape (numB i) (2*center i) r
      (by omega) (numB_shape i hi)
    constructor
    · convert hs using 1 <;> omega
    · rw [mul_coeff_zero, coeff_one_add_X_pow, comp_square_coeff]
      simpa using numB_coeff_pos i hi 0 (by omega)
  | succ m him ih =>
    intro r hr
    obtain ⟨hs,hp⟩ := ih (r-1) (by omega)
    have hlen : 1 ≤ 2*jumpLength m := by
      have h' := jumpLength_pos m
      omega
    have hd := center_step m
    have hcenter := maskedBlock_degree_lower m i him
    rw [maskedBlock_step m i r him (by omega)]
    constructor
    · have ht := uniform_product_shape (maskedBlock m i (r-1))
        (2*center (2*m)+(r-1)-2*i) (2*jumpLength m) hlen hs hp
      have he : 2*center (2*m)+(r-1)-2*i+2*jumpLength m-1 =
          2*center (2*(m+1))+r-2*i := by
        rw [show 2*(m+1)=2*m+2 by omega]
        omega
      rw [he] at ht
      exact ht
    · rw [mul_coeff_zero, uniform_coeff]
      simp only [show 0 < 2*jumpLength m by omega, ite_true, mul_one]
      exact hp

noncomputable def residualBlock (m i : ℕ) : ℤ[X] :=
  maskedBlock m i (2*i-1)

lemma residualBlock_mul (m i : ℕ) (hi : 1 ≤ i) :
    (1+X)*residualBlock m i = sourceBlock m i := by
  unfold residualBlock maskedBlock sourceBlock
  have h : (1+X : ℤ[X])^(2*i) = (1+X)^(2*i-1)*(1+X) := by
    rw [← pow_succ, show 2*i-1+1=2*i by omega]
  rw [h]
  ring

/-- Every high source block contributes nonnegative residual curvature
in the same growing central band, independently of its jump lengths. -/
theorem residualBlock_central_curvature (m i u : ℕ)
    (hm : 144 ≤ m) (hi : m/2 < i) (him : i ≤ m)
    (hu : 32*(u+1)^2 ≤ m) :
    0 ≤ curvature (residualBlock m i) ((center (2*m):ℤ)-1-u) := by
  let t := (m-2)/4
  let r := 2*i-1-(2*t+1)
  let d := center (2*m)-1-t
  have hr : m-i+1 ≤ r := by dsimp [r,t]; omega
  have hct := center_double m
  have hd : 2*center (2*m)+r-2*i=2*d := by dsimp [r,d,t]; omega
  have hs := (maskedBlock_shape m i (by omega) him r hr).1
  rw [hd] at hs
  have hb : 8*(u+1)^2 ≤ t+1 := by dsimp [t]; omega
  have h := odd_mask_curvature (maskedBlock m i r) d t u hs hb
  have hfactor : residualBlock m i = (1+X)^(2*t+1)*maskedBlock m i r := by
    unfold residualBlock maskedBlock
    have he : 2*i-1=r+(2*t+1) := by dsimp [r,t]; omega
    rw [he, pow_add]
    ring
  rw [hfactor]
  have hz : (d:ℤ)+t-u=(center (2*m):ℤ)-1-u := by dsimp [d,t]; omega
  rw [← hz]
  exact h

#print axioms odd_mask_curvature
#print axioms maskedBlock_shape
#print axioms residualBlock_central_curvature
end Swarm.BBFM7.ResidualCentralBlocks
