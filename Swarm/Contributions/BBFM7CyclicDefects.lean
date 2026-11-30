import BBFM.Binary.BlockMonotonicity
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Grouped curvature of paired masks

The bivariate telescoping identity handles an entire antidiagonal at once.
The normalized coefficient comparison is unconditional for the masks.
It does NOT assert the comparison for the lifted lower source blocks.
-/

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.CyclicDefects
noncomputable section

def Z : ℤ[X] := (1 + X)^2
def Y : ℤ[X] := 1 + X^2
def mask (a q : ℕ) : ℤ[X] := Z^a * Y^q

private lemma one_shape : HasShape (1 : ℤ[X]) 0 := by
  constructor
  · intro k hk
    simp [coeff_one, show k ≠ 0 by omega]
  · intro k hk
    have h : k = 0 := by omega
    subst k
    simp
  · intro k
    simp only [coeff_one]
    split_ifs <;> norm_num
  · intro k hk
    omega

theorem mask_shape (a q : ℕ) (ha : 1 ≤ a) :
    HasShape (mask a q) (2*(a+q)) := by
  have hq : HasShape ((1+X : ℤ[X])^q) q := by
    simpa only [mul_one, zero_add] using binomial_mul_shape 1 0 q one_shape
  have h := binomial_comp_square_shape _ q (2*a) (by omega) hq
  have he : ((1+X : ℤ[X])^(2*a))*(((1+X)^q).comp (X^2)) =
      mask a q := by
    simp only [mask, Z, Y, pow_comp, add_comp, one_comp, X_comp, ← pow_mul]
  rw [he] at h
  convert h using 1 <;> omega

private lemma derivative_Z_euler : (1+X)*derivative Z = C (2 : ℤ)*Z := by
  unfold Z
  rw [derivative_pow_succ (1+X) 1]
  norm_num [derivative_add, derivative_X] <;> ring

private lemma derivative_Z_pow_euler (a : ℕ) :
    (1+X)*derivative (Z^a) = C (2*(a : ℤ))*Z^a := by
  induction a with
  | zero => simp
  | succ a ih =>
      calc
        _ = ((1+X)*derivative (Z^a))*Z+Z^a*((1+X)*derivative Z) := by
          rw [pow_succ, derivative_mul]
          ring
        _ = _ := by
          rw [ih, derivative_Z_euler, pow_succ]
          push_cast
          rw [show (2 : ℤ)*((a : ℤ)+1)=2*(a : ℤ)+2 by ring, C_add]
          ring

private lemma derivative_Y : derivative Y = C (2 : ℤ)*X := by
  simp [Y, derivative_add, derivative_X_sq]

/-- Euler identity for a mixed paired mask and its one-fewer-pair kernel. -/
theorem mask_euler (a q : ℕ) :
    C (2*((a : ℤ)+(q : ℤ)+1))*mask a (q+1) -
      (1+X)*derivative (mask a (q+1)) =
      C (2*((q : ℤ)+1))*(1-X)*mask a q := by
  have hprod :
      (1+X)*derivative (Z^a*Y^(q+1)) =
        ((1+X)*derivative (Z^a))*Y^(q+1) +
          Z^a*((1+X)*derivative (Y^(q+1))) := by
    rw [derivative_mul]
    ring
  unfold mask
  rw [hprod, derivative_Z_pow_euler, derivative_pow_succ, derivative_Y]
  push_cast
  rw [show (2 : ℤ)*((a : ℤ)+(q : ℤ)+1)=2*(a : ℤ)+2*((q : ℤ)+1) by ring]
  simp only [C_add, C_mul, C_1, pow_succ Y q]
  unfold Y
  ring

def prevCoeff (P : ℤ[X]) (k : ℕ) : ℤ :=
  if k = 0 then 0 else P.coeff (k-1)

private lemma mask_euler_coeff (a q k : ℕ) :
    (2*((a : ℤ)+(q : ℤ)+1)-(k : ℤ))*(mask a (q+1)).coeff k -
      ((k : ℤ)+1)*(mask a (q+1)).coeff (k+1) =
      2*((q : ℤ)+1)*((mask a q).coeff k-prevCoeff (mask a q) k) := by
  have h := congrArg (fun P : ℤ[X] => P.coeff k) (mask_euler a q)
  change (C (2*((a : ℤ)+(q : ℤ)+1))*mask a (q+1) -
      (1+X)*derivative (mask a (q+1))).coeff k =
      (C (2*((q : ℤ)+1))*(1-X)*mask a q).coeff k at h
  cases k with
  | zero =>
      simpa [prevCoeff, coeff_sub, mul_coeff_zero, coeff_derivative] using h
  | succ k =>
      have hR : (C (2*((q : ℤ)+1))*(1-X)*mask a q).coeff (k+1) =
          2*((q : ℤ)+1)*((mask a q).coeff (k+1)-(mask a q).coeff k) := by
        rw [mul_assoc, coeff_C_mul, sub_mul, one_mul, coeff_sub, coeff_X_mul]
      rw [coeff_sub, coeff_C_mul, add_mul, one_mul, coeff_add, coeff_X_mul,
        coeff_derivative, coeff_derivative, hR] at h
      simp only [prevCoeff, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
      push_cast at h ⊢
      nlinarith only [h]

private lemma binomial_euler_coeff (n k : ℕ) :
    ((k : ℤ)+1)*(Z^n).coeff (k+1) =
      (2*(n : ℤ)-(k : ℤ))*(Z^n).coeff k := by
  have h := congrArg (fun P : ℤ[X] => P.coeff k) (derivative_Z_pow_euler n)
  change ((1+X)*derivative (Z^n)).coeff k =
      (C (2*(n : ℤ))*Z^n).coeff k at h
  cases k with
  | zero =>
      simpa [mul_coeff_zero, coeff_derivative] using h
  | succ k =>
      rw [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_derivative,
        coeff_derivative, coeff_C_mul] at h
      push_cast at h ⊢
      nlinarith only [h]

/-- Ordinary full binomial coefficients dominate the adjacent normalized
growth of a paired mask on its lower half. No log-concavity hypothesis. -/
theorem mask_wronskian_nonneg (a q k : ℕ) (ha : 1 ≤ a) (hk : k ≤ a+q) :
    0 ≤ (Z^(a+q+1)).coeff (k+1)*(mask a (q+1)).coeff k -
      (mask a (q+1)).coeff (k+1)*(Z^(a+q+1)).coeff k := by
  have hs := mask_shape a q ha
  have hc : 0 ≤ (mask a q).coeff k-prevCoeff (mask a q) k := by
    cases k with
    | zero => simpa [prevCoeff] using hs.nonneg 0
    | succ k =>
        simpa [prevCoeff] using sub_nonneg.mpr (hs.mono k (by omega))
  have hb : 0 ≤ (Z^(a+q+1)).coeff k := by
    unfold Z
    rw [← pow_mul]
    exact binomial_coeff_nonneg _ _
  have hA := mask_euler_coeff a q k
  have hB := binomial_euler_coeff (a+q+1) k
  push_cast at hB
  have he :
      ((k : ℤ)+1)*((Z^(a+q+1)).coeff (k+1)*(mask a (q+1)).coeff k -
        (mask a (q+1)).coeff (k+1)*(Z^(a+q+1)).coeff k) =
      (2*((a : ℤ)+(q : ℤ)+1)-(k : ℤ))*((Z^(a+q+1)).coeff k)*
        (mask a (q+1)).coeff k -
        (((k : ℤ)+1)*(mask a (q+1)).coeff (k+1))*(Z^(a+q+1)).coeff k := by
    calc
      _ = (((k : ℤ)+1)*(Z^(a+q+1)).coeff (k+1))*(mask a (q+1)).coeff k -
          (((k : ℤ)+1)*(mask a (q+1)).coeff (k+1))*(Z^(a+q+1)).coeff k := by ring
      _ = _ := by rw [hB]
  have he' :
      ((k : ℤ)+1)*((Z^(a+q+1)).coeff (k+1)*(mask a (q+1)).coeff k -
        (mask a (q+1)).coeff (k+1)*(Z^(a+q+1)).coeff k) =
      (2*((q : ℤ)+1)*((mask a q).coeff k-prevCoeff (mask a q) k))*
        (Z^(a+q+1)).coeff k := by
    rw [he, ← hA]
    ring
  have hp : 0 ≤ (2*((q : ℤ)+1)*((mask a q).coeff k-prevCoeff (mask a q) k))*
      (Z^(a+q+1)).coeff k := mul_nonneg (mul_nonneg (by positivity) hc) hb
  rw [← he'] at hp
  exact (mul_le_mul_left₀ (show 0 < (k : ℤ)+1 by positivity)).mp (by simpa using hp)

section Ring
variable {R : Type*} [CommRing R]

/-- Complete homogeneous two-variable sum, in recursive form. -/
def pairSumR (u v : R) : ℕ → R
  | 0 => 1
  | l+1 => u*pairSumR u v l+v^(l+1)

theorem pairSumR_eq_sum (u v : R) (l : ℕ) :
    pairSumR u v l = ∑ i ∈ range (l+1), u^(l-i)*v^i := by
  induction l with
  | zero => simp [pairSumR]
  | succ l ih =>
      calc
        _ = (∑ i ∈ range (l+1), u*(u^(l-i)*v^i))+v^(l+1) := by
          rw [pairSumR, ih, mul_sum]
        _ = _ := by
          rw [Finset.sum_range_succ (fun i => u^(l+1-i)*v^i) (l+1)]
          simp only [Nat.sub_self, pow_zero, one_mul]
          congr 1
          apply sum_congr rfl
          intro i hi
          have he : l+1-i=l-i+1 := by
            have hh := mem_range.mp hi
            omega
          rw [he, pow_succ]
          ring

theorem pairSumR_telescope (u v : R) (l : ℕ) :
    (u-v)*pairSumR u v l = u^(l+1)-v^(l+1) := by
  induction l with
  | zero => simp [pairSumR]
  | succ l ih =>
      calc
        _ = u*((u-v)*pairSumR u v l)+(u-v)*v^(l+1) := by
          rw [pairSumR]
          ring
        _ = _ := by
          rw [ih, pow_succ u (l+1), pow_succ v (l+1)]
          ring

def zz (x : R) : R := (1+x)^2
def yy (x : R) : R := 1+x^2

/-- Bivariate high-antidiagonal telescoping, without division or a
nonvanishing assumption. The result holds in every commutative ring. -/
theorem high_mask_telescoping (x y : R) (r l : ℕ) :
    2*(x-y)*(1-x*y)*
      (zz x^r*zz y^r*pairSumR (zz x*yy y) (yy x*zz y) l) =
      zz x^(r+(l+1))*(zz y^r*yy y^(l+1)) -
        zz y^(r+(l+1))*(zz x^r*yy x^(l+1)) := by
  have he : zz x*yy y-yy x*zz y=2*(x-y)*(1-x*y) := by
    unfold zz yy
    ring
  rw [← he]
  calc
    _ = zz x^r*zz y^r*
        ((zz x*yy y-yy x*zz y)*pairSumR (zz x*yy y) (yy x*zz y) l) := by ring
    _ = _ := by
      rw [pairSumR_telescope, mul_pow (zz x) (yy y), mul_pow (yy x) (zz y),
        pow_add (zz x) r (l+1), pow_add (zz y) r (l+1)]
      ring

end Ring
end
end Swarm.BBFM7.CyclicDefects

#print axioms Swarm.BBFM7.CyclicDefects.mask_wronskian_nonneg
#print axioms Swarm.BBFM7.CyclicDefects.high_mask_telescoping
