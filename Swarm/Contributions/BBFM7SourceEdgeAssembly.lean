import Swarm.Contributions.BBFM7SourceEdgeSlope

open Polynomial BinaryShape BinaryResearch
open Swarm.BBFM7.SlopeEdgeBudget
open Swarm.BBFM7.PairedKernelSlope
open Swarm.BBFM7.SourceEdgeSlope
open Swarm.BBFM7.BlockGrowth Swarm.BBFM7.SourceGrowth Swarm.BBFM7DoublePC

namespace Swarm.BBFM7.SourceEdgeAssembly

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- Clear positive denominators exactly: the normalized edge budget
is the literal terminal mixed-slope determinant, not a surrogate. -/
theorem slope_region_triples (M k a0 a1 a2 b0 b1 b2 : ℝ)
    (hk : 1 ≤ k) (hM : 128*(k+2) ≤ M)
    (hcube : 512*(k+2)^3 ≤ M^2)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (haL : (M-k-1)*a0 ≤ (k+1)*a1) (haU : k*a1 ≤ (M+2*k)*a0)
    (hbL : (M-k+1)*b0 ≤ k*b1) (hbU : k*b1 ≤ (M+k-1)*b0)
    (haL' : (M-(k+1)-1)*a1 ≤ ((k+1)+1)*a2)
    (haU' : (k+1)*a2 ≤ (M+2*(k+1))*a1)
    (hbL' : (M-(k+1)+1)*b1 ≤ (k+1)*b2)
    (hbU' : (k+1)*b2 ≤ (M+(k+1)-1)*b1)
    (hpc : b2*(b1+(M-2)*b0) ≤ b1*(M*b1-b0)) :
    2*(a0*b1-b0*a1)*(b2*a1-a2*b1) ≤ a1^2*(b1^2-b0*b2) := by
  let a := a1/a0
  let a' := a2/a1
  let b := b1/b0
  let b' := b2/b1
  have hAL : M-k-1 ≤ (k+1)*a := by
    dsimp [a]
    rw [← mul_div_assoc, le_div_iff₀ ha0]
    exact haL
  have hAU : k*a ≤ M+2*k := by
    dsimp [a]
    rw [← mul_div_assoc, div_le_iff₀ ha0]
    exact haU
  have hBL : M-k+1 ≤ k*b := by
    dsimp [b]
    rw [← mul_div_assoc, le_div_iff₀ hb0]
    exact hbL
  have hBU : k*b ≤ M+k-1 := by
    dsimp [b]
    rw [← mul_div_assoc, div_le_iff₀ hb0]
    exact hbU
  have hAL' : M-(k+1)-1 ≤ ((k+1)+1)*a' := by
    dsimp [a']
    rw [← mul_div_assoc, le_div_iff₀ ha1]
    exact haL'
  have hAU' : (k+1)*a' ≤ M+2*(k+1) := by
    dsimp [a']
    rw [← mul_div_assoc, div_le_iff₀ ha1]
    exact haU'
  have hBL' : M-(k+1)+1 ≤ (k+1)*b' := by
    dsimp [b']
    rw [← mul_div_assoc, le_div_iff₀ hb1]
    exact hbL'
  have hBU' : (k+1)*b' ≤ M+(k+1)-1 := by
    dsimp [b']
    rw [← mul_div_assoc, div_le_iff₀ hb1]
    exact hbU'
  have hPC : b'*(b+M-2) ≤ M*b-1 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hb0 hb1)).mp
    calc
      _ = b2*(b1+(M-2)*b0) := by
        dsimp [b,b']
        field_simp [hb0.ne',hb1.ne'] <;> ring
      _ ≤ b1*(M*b1-b0) := hpc
      _ = _ := by
        dsimp [b]
        field_simp [hb0.ne'] <;> ring
  have h := slope_region M k a a' b b' hk hM hcube
    hAL hAU hBL hBU hAL' hAU' hBL' hBU' hPC
  let D := a0*a1*b0*b1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hl : (2*(b-a)*(b'-a'))*D = 2*(a0*b1-b0*a1)*(b2*a1-a2*b1) := by
    dsimp [a,a',b,b',D]
    field_simp [ha0.ne',ha1.ne',hb0.ne',hb1.ne'] <;> ring
  have hr : (a*(b-b'))*D = a1^2*(b1^2-b0*b2) := by
    dsimp [a,b,b',D]
    field_simp [ha0.ne',hb0.ne',hb1.ne'] <;> ring
  have hh := mul_le_mul_of_nonneg_right h hD
  rwa [hl,hr] at hh

/-- The exact recurrence mixed term in the growing edge region.
This uses only the already needed smaller-source doubled-PC induction;
the remaining middle region and residual-PC induction stay separate. -/
theorem source_slope_region (m k : ℕ) (hm : 50 ≤ m)
    (hk : 1 ≤ k) (hkc : k ≤ center (2*m))
    (hM : 128*(k+2) ≤ 2*m) (hcube : 512*(k+2)^3 ≤ (2*m)^2)
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i)) :
    let A := jump (m-1)*numB (2*(m-1))
    let B := (1+X)^(2*m)*(numB m).comp (X^2)
    2*(A.coeff (k-1)*B.coeff k-B.coeff (k-1)*A.coeff k)*
      (B.coeff (k+1)*A.coeff k-A.coeff (k+1)*B.coeff k) ≤
      (A.coeff k)^2*((B.coeff k)^2-B.coeff (k-1)*B.coeff (k+1)) := by
  let A : ℤ[X] := jump (m-1)*numB (2*(m-1))
  let B : ℤ[X] := (1+X)^(2*m)*(numB m).comp (X^2)
  change 2*(A.coeff (k-1)*B.coeff k-B.coeff (k-1)*A.coeff k)*
      (B.coeff (k+1)*A.coeff k-A.coeff (k+1)*B.coeff k) ≤
      (A.coeff k)^2*((B.coeff k)^2-B.coeff (k-1)*B.coeff (k+1))
  have hs := source_recurrence_summands_shape (m-1) (by omega)
  have hAsh : HasShape A (2*center (2*m)) := by
    simpa only [A, show 2*(m-1)+2=2*m by omega] using hs.1
  have hBsh : HasShape B (2*center (2*m)) := by
    simpa only [B, show 2*(m-1)+2=2*m by omega, show m-1+1=m by omega] using hs.2
  have hA0 : 0 < A.coeff 0 := by
    dsimp [A]
    rw [Polynomial.mul_coeff_zero, jump_coeff_zero, one_mul]
    exact numB_coeff_pos (2*(m-1)) (by omega) 0 (by omega)
  have hB0 : 0 < B.coeff 0 := by
    dsimp [B]
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, add_zero, one_pow, one_mul,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
      ← Polynomial.coeff_zero_eq_eval_zero]
    exact numB_coeff_pos m (by omega) 0 (by omega)
  have ha0 := shape_coeff_pos A _ hAsh hA0 (k-1) (by omega)
  have ha1 := shape_coeff_pos A _ hAsh hA0 k (by omega)
  have hb0 := shape_coeff_pos B _ hBsh hB0 (k-1) (by omega)
  have hb1 := shape_coeff_pos B _ hBsh hB0 k (by omega)
  have hBpc : PowerConcave (2*(m : ℤ)-1) B :=
    smoothing_doublePC m (by omega) (hpc m (by omega) le_rfl)
  have hBg := growth_of_pc (2*(m : ℤ)-1) B _ (by omega) hBsh hB0 hBpc
  have hAL (t : ℕ) (ht : 1 ≤ t) :
      (2*(m : ℤ)-(t : ℤ)-1)*A.coeff (t-1) ≤ ((t : ℤ)+1)*A.coeff t :=
    geometric_lower_adjacent m t (by omega) ht
  have hAU (t : ℕ) (ht : 1 ≤ t) :
      (t : ℤ)*A.coeff t ≤ (2*(m : ℤ)+2*(t : ℤ))*A.coeff (t-1) := by
    have h := geometric_upper m (by omega) hpc (t-1)
    dsimp at h
    rw [Nat.sub_add_cancel ht,Nat.cast_sub ht,Nat.cast_one] at h
    convert h using 1 <;> ring
  have hBL (t : ℕ) (ht : 1 ≤ t) :
      (2*(m : ℤ)-(t : ℤ)+1)*B.coeff (t-1) ≤ (t : ℤ)*B.coeff t := by
    have h := binomial_mask_lower (numB m) (2*m) (numB_nonneg m) (t-1)
    dsimp at h
    rw [Nat.sub_add_cancel ht,Nat.cast_sub ht,Nat.cast_one] at h
    push_cast at h
    convert h using 1 <;> ring
  have hBU (t : ℕ) (ht : 1 ≤ t) :
      (t : ℤ)*B.coeff t ≤ (2*(m : ℤ)+(t : ℤ)-1)*B.coeff (t-1) := by
    have h := hBg (t-1)
    rw [Nat.sub_add_cancel ht,Nat.cast_sub ht,Nat.cast_one] at h
    convert h using 1 <;> ring
  have hAL' := hAL (k+1) (by omega)
  have hAU' := hAU (k+1) (by omega)
  have hBL' := hBL (k+1) (by omega)
  have hBU' := hBU (k+1) (by omega)
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hAL' hAU' hBL' hBU'
  have hp := hBpc (k : ℤ)
  rw [show (k : ℤ)-1=((k-1 : ℕ) : ℤ) by omega,
    show (k : ℤ)+1=((k+1 : ℕ) : ℤ) by omega,
    intCoeff_nat,intCoeff_nat,intCoeff_nat] at hp
  have hp' := (powerConcaveAt_iff _ _ _ _).mp hp
  have hp'' : B.coeff (k+1)*(B.coeff k+(2*(m : ℤ)-2)*B.coeff (k-1)) ≤
      B.coeff k*(2*(m : ℤ)*B.coeff k-B.coeff (k-1)) := by
    convert hp' using 1 <;> ring
  have hh := slope_region_triples (2*(m : ℝ)) (k : ℝ)
    (A.coeff (k-1) : ℝ) (A.coeff k : ℝ) (A.coeff (k+1) : ℝ)
    (B.coeff (k-1) : ℝ) (B.coeff k : ℝ) (B.coeff (k+1) : ℝ)
    (by exact_mod_cast hk) (by exact_mod_cast hM) (by exact_mod_cast hcube)
    (by exact_mod_cast ha0) (by exact_mod_cast ha1) (by exact_mod_cast hb0) (by exact_mod_cast hb1)
    (by exact_mod_cast hAL k hk) (by exact_mod_cast hAU k hk)
    (by exact_mod_cast hBL k hk) (by exact_mod_cast hBU k hk)
    (by exact_mod_cast hAL') (by exact_mod_cast hAU')
    (by exact_mod_cast hBL') (by exact_mod_cast hBU') (by exact_mod_cast hp'')
  exact_mod_cast hh

#print axioms source_slope_region
end Swarm.BBFM7.SourceEdgeAssembly
