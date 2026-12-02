import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Scalar and finite-sum components for the explicit middle-region density
argument in research/BBFM7/notes/explicit-middle-density-inverse.md.
The source-level mathematical proof is not yet formalized here.
-/

open Finset

namespace Swarm.BBFM7.ExplicitMiddleDensity

theorem density_centered_square {ι : Type*} [Fintype ι]
    (p g err : ι → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hP : ∑ i, p i = 1) (hG : ∑ i, p i * g i = 1)
    (hpoint : ∀ i, (g i)^2 ≤ C * g i + err i) :
    ∑ i, p i * (g i - 1)^2 ≤ C - 1 + ∑ i, p i * err i := by
  classical
  have h1 : (∑ i, p i * (g i)^2) ≤ C + ∑ i, p i * err i := by
    calc
      _ ≤ ∑ i, p i * (C * g i + err i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hp i)
      _ = C * (∑ i, p i * g i) + ∑ i, p i * err i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hG, mul_one]
  have hid : (∑ i, p i * (g i - 1)^2) =
      (∑ i, p i * (g i)^2) - 2 * (∑ i, p i * g i) + ∑ i, p i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hid, hP, hG]
  linarith

theorem centered_shift_square (a b : ℝ) :
    (a+b)^2 ≤ (33/32)*a^2+33*b^2 := by
  nlinarith only [sq_nonneg (a-32*b)]

theorem centered_moment_transfer {ι : Type*} [Fintype ι]
    (p q x err : ι → ℝ) (C : ℝ)
    (hpoint : ∀ i, q i * (x i)^2 ≤ C * (p i * (x i)^2) + err i) :
    (∑ i, q i * (x i)^2) ≤ C * (∑ i, p i * (x i)^2) + ∑ i, err i := by
  classical
  calc
    _ ≤ ∑ i, (C * (p i * (x i)^2) + err i) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem mixed_budget (m k alpha delta d0 d1 : ℝ)
    (hm : 0 < m) (hk : 0 ≤ k) (ha : 0 ≤ alpha)
    (hsize : 20*k ≤ m)
    (hA : (15/32)*(k+1) ≤ m*alpha)
    (hB : 15/32 ≤ m*delta)
    (herr : m^3*(d0*d1) ≤ (47/32)^2*k*(k+1)) :
    2*d0*d1 < alpha*delta := by
  have hk1 : 0 < k+1 := by linarith
  have hnum : 2*(47/32:ℝ)^2*k < (15/32:ℝ)^2*m := by
    linarith only [hsize, hm]
  have hmul := mul_lt_mul_of_pos_right hnum hk1
  have hp := mul_le_mul hA hB (by norm_num : 0 ≤ (15/32:ℝ))
    (mul_nonneg hm.le ha)
  have hp' := mul_le_mul_of_nonneg_left hp hm.le
  have hq : m^3*(2*d0*d1) < m^3*(alpha*delta) := by
    nlinarith only [herr, hmul, hp']
  by_contra! hn
  have hbad := mul_le_mul_of_nonneg_left hn (pow_nonneg hm.le 3)
  linarith

theorem relative_perturbation_budget (e : ℝ)
    (he : 0 ≤ e) (h : e ≤ 1/128) :
    (1+e)^2 ≤ (1+5*e)*(1-e)^2 := by
  have h1 : 0 ≤ e*(1-10*e) := mul_nonneg he (by linarith)
  have h3 : 0 ≤ e^3 := pow_nonneg he 3
  nlinarith only [h1, h3]

theorem pc_of_explicit_margin (m k p u v : ℝ)
    (hm : 9 < m) (hk : 0 ≤ k) (hp : 4*m-1 ≤ p)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v)
    (hmargin : 9 ≤ 16*(k+1)*(1-u*v))
    (hratio : 16*(k+1)*v ≤ 35*m) :
    (1-u)*(v-1) < p*(1-u*v) := by
  have ht : 0 < 16*(k+1) := by linarith
  have hD : 0 ≤ 1-u*v := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg ht h
    linarith only [hh, hmargin]
  have hp0 : 0 ≤ 4*m-1 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hmargin hp0
  have h2 := mul_le_mul_of_nonneg_right hp (mul_nonneg ht.le hD)
  have hs : (1-u)*(v-1) ≤ v := by
    nlinarith only [mul_nonneg hu hv, hu1]
  have hs' := mul_le_mul_of_nonneg_left hs ht.le
  have hgoal : (16*(k+1))*((1-u)*(v-1)) <
      (16*(k+1))*(p*(1-u*v)) := by
    nlinarith only [h1,h2,hs',hratio,hm]
  by_contra! hn
  have hbad := mul_le_mul_of_nonneg_left hn ht.le
  linarith

theorem weighted_deletion_constant : (8/25:ℝ) < (63/193)*(256/257) := by norm_num

theorem elementary_numeric_budgets :
    (17/32:ℝ)*(10/7)*(15/8)+1/32 < 47/32 ∧
    2*(47/32:ℝ)^2/20 < (15/32)^2 ∧
    (17/8:ℝ)*(13/256+25/16)*((5/4)*(13/256)+(5/2)*(25/16)) <109/8 ∧
    (4/7:ℝ)-6/4096 ≥9/16 ∧
    2*(17/16:ℝ)*(257/256)^2 ≤35/16 := by
  norm_num

end Swarm.BBFM7.ExplicitMiddleDensity
