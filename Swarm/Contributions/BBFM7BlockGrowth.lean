import BBFM.Binary.UniformProducts
import BBFM.Binary.BlockMonotonicity

/-!
A coefficient-growth invariant substantially weaker than power-concavity.
It can be transported through a dyadic lift even when the mask is too short
for the existing minimal-refinement power-concavity theorem.
-/

open Polynomial Finset BinaryResearch BinaryShape BinaryUniformPower

namespace Swarm.BBFM7.BlockGrowth
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def Growth (q : ℤ) (P : ℤ[X]) : Prop :=
  ∀ k : ℕ, ((k : ℤ) + 1) * P.coeff (k+1) ≤ (q + (k : ℤ)) * P.coeff k

noncomputable def slack (q : ℤ) (P : ℤ[X]) : ℤ[X] :=
  C q * P - (1-X) * P.derivative

lemma slack_coeff (q : ℤ) (P : ℤ[X]) (k : ℕ) :
    (slack q P).coeff k =
      (q+(k : ℤ))*P.coeff k - ((k : ℤ)+1)*P.coeff (k+1) := by
  cases k with
  | zero =>
    simp [slack, sub_mul, coeff_sub, coeff_C_mul, coeff_derivative]
  | succ k =>
    simp only [slack, sub_mul, coeff_sub, coeff_C_mul, one_mul,
      coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem growth_iff_slack (q : ℤ) (P : ℤ[X]) :
    Growth q P ↔ ∀ k, 0 ≤ (slack q P).coeff k := by
  constructor
  · intro h k
    rw [slack_coeff]
    exact sub_nonneg.mpr (h k)
  · intro h k
    have hh := h k
    rw [slack_coeff] at hh
    exact sub_nonneg.mp hh

/-- Exact negative-binomial upper growth bound propagated from local PC,
including the left boundary and the zero tail. -/
theorem growth_of_pc (p : ℤ) (P : ℤ[X]) (d : ℕ)
    (hp : 1 ≤ p) (hs : HasShape P d) (h0 : 0 < P.coeff 0)
    (hpc : PowerConcave p P) : Growth (p+1) P := by
  intro k
  induction k with
  | zero =>
    have h : PowerConcaveAt p 0 (P.coeff 0) (P.coeff 1) := by
      simpa [intCoeff] using hpc 0
    have hh := (powerConcaveAt_iff p 0 (P.coeff 0) (P.coeff 1)).mp h
    have hm : 0 ≤ P.coeff 0 * ((p+1)*P.coeff 0-P.coeff 1) := by
      nlinarith only [hh]
    have hr := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm h0)
    simpa using hr
  | succ k ih =>
    by_cases hkd : k+1 ≤ d
    · let a := P.coeff k
      let b := P.coeff (k+1)
      let c := P.coeff (k+2)
      let t : ℤ := (k : ℤ)+1
      have ha : 0 ≤ a := hs.nonneg _
      have hb : 0 < b := shape_coeff_pos P d hs h0 (k+1) hkd
      have hprev : t*b ≤ (p+t)*a := by
        dsimp [a,b,t]
        convert ih using 1 <;> ring
      have hlocal : PowerConcaveAt p a b c := by
        have h := hpc ((k+1 : ℕ) : ℤ)
        rw [show ((k+1 : ℕ) : ℤ)-1=(k : ℤ) by omega,
          show ((k+1 : ℕ) : ℤ)+1=((k+2 : ℕ) : ℤ) by omega,
          intCoeff_nat,intCoeff_nat,intCoeff_nat] at h
        exact h
      have hcurv := (powerConcaveAt_iff p a b c).mp hlocal
      have hfactor : 0 < b+(p-1)*a :=
        add_pos_of_pos_of_nonneg hb (mul_nonneg (by omega) ha)
      have hidentity :
          (b+(p-1)*a)*((p+t+1)*b-(t+1)*c) =
            p*b*((p+t)*a-t*b) +
            (t+1)*(b*((p+1)*b-a)-c*(b+(p-1)*a)) := by ring
      have hfirst : 0 ≤ p*b*((p+t)*a-t*b) :=
        mul_nonneg (mul_nonneg (by omega) hb.le) (sub_nonneg.mpr hprev)
      have ht : 0 ≤ t+1 := by dsimp [t]; positivity
      have hsecond : 0 ≤ (t+1)*(b*((p+1)*b-a)-c*(b+(p-1)*a)) :=
        mul_nonneg ht (sub_nonneg.mpr hcurv)
      have hprod : 0 ≤ (b+(p-1)*a)*((p+t+1)*b-(t+1)*c) := by
        rw [hidentity]
        exact add_nonneg hfirst hsecond
      have hr := sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hfactor)
      dsimp [a,b,c,t] at hr
      push_cast at hr ⊢
      rw [show k + 1 + 1 = k + 2 by omega]
      ring_nf at hr ⊢
      exact hr
    · rw [hs.support (k+1) (by omega), hs.support (k+1+1) (by omega)]
      simp

/-- Dyadic refinement of the growth bound. In contrast to PC refinement,
no restriction relating mask length to the input PC parameter is needed. -/
theorem refinement_growth (Q : ℤ[X]) (q s : ℤ) (r : ℕ)
    (hQ : ∀ k, 0 ≤ Q.coeff k) (hg : Growth q Q)
    (hleft : (r : ℤ)+1 ≤ s) (hright : 2*q ≤ s+(r : ℤ)+1) :
    Growth s (((1+X)^ (r+1)) * Q.comp (X^2)) := by
  let Z : ℤ[X] := (1+X)^r
  let V : ℤ[X] := Q.comp (X^2)
  let L : ℤ[X] := C (s-((r : ℤ)+1)) +
    C (s+((r : ℤ)+1)-2*q)*X
  have hL : ∀ k, 0 ≤ L.coeff k := by
    intro k
    simp only [L, coeff_add, coeff_C, coeff_C_mul, coeff_X]
    split_ifs <;> omega
  have hZ : ∀ k, 0 ≤ Z.coeff k := binomial_coeff_nonneg r
  have hV : ∀ k, 0 ≤ V.coeff k := nonneg_comp_X_pow Q 2 (by decide) hQ
  have hT : ∀ k, 0 ≤ ((slack q Q).comp (X^2)).coeff k :=
    nonneg_comp_X_pow _ 2 (by decide) ((growth_iff_slack q Q).mp hg)
  have h2X : ∀ k, 0 ≤ (C (2 : ℤ)*X).coeff k := by
    intro k
    simpa using two_X_coeff_nonneg k
  have he :
      slack s (((1+X)^(r+1))*Q.comp (X^2)) =
        L*Z*V + C (2 : ℤ)*X*Z*(slack q Q).comp (X^2) := by
    dsimp [L,Z,V,slack]
    rw [derivative_mul, derivative_pow_succ, derivative_add, derivative_one,
      derivative_X, derivative_comp, derivative_X_sq]
    simp only [zero_add, mul_one, sub_comp, mul_comp, C_comp, one_comp,
      X_comp, C_add, C_sub, C_mul, C_1, C_ofNat, Nat.cast_succ, pow_succ]
    ring
  apply (growth_iff_slack s _).mpr
  intro k
  rw [he,coeff_add]
  exact add_nonneg
    (coeff_mul_nonneg _ _ (coeff_mul_nonneg _ _ hL hZ) hV k)
    (coeff_mul_nonneg _ _ (coeff_mul_nonneg _ _ h2X hZ) hT k)

#print axioms growth_of_pc
#print axioms refinement_growth

end Swarm.BBFM7.BlockGrowth
