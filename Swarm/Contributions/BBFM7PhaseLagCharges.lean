import Swarm.Contributions.BBFM7SourcePhaseDomination

/-!
Exact backward charging of positive phase coefficients and closed
capped-geometric moments. No dependence assumptions enter the lag
bound; it holds for every individual path.
-/
namespace Swarm.BBFM7.PhaseDomination

open Finset
open scoped BigOperators

noncomputable section

theorem capped_mean_identity (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (1-r)*geoMean K r = r*(1-r^K) := by
  rw [geoMean_tail K r hr hr1]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [pow_succ]
    ring

theorem capped_second_identity (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (1-r)^2*geoSecond K r =
      r*((1+r)-((2*(K : ℝ)+1)-(2*(K : ℝ)-1)*r)*r^K) := by
  rw [geoSecond_tail K r hr hr1]
  induction K with
  | zero => simp <;> ring
  | succ K ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    simp only [pow_succ]
    ring

theorem cap_mean_one (K : ℕ) : geoMean K 1 = (K : ℝ) := by
  rw [geoMean_tail K 1 (by norm_num) (by norm_num)]
  simp

theorem cap_second_one (K : ℕ) : geoSecond K 1 = (K : ℝ)^2 := by
  rw [geoSecond_tail K 1 (by norm_num) (by norm_num)]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    push_cast
    simp only [one_pow, mul_one]
    ring

theorem capped_mean_formula (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    geoMean K r = r*(1-r^K)/(1-r) := by
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr hr1))).mpr
  rw [mul_comm (geoMean K r), capped_mean_identity K r hr hr1.le]

theorem capped_second_formula (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    geoSecond K r =
      r*((1+r)-((2*(K : ℝ)+1)-(2*(K : ℝ)-1)*r)*r^K)/(1-r)^2 := by
  apply (eq_div_iff (pow_ne_zero 2 (ne_of_gt (sub_pos.mpr hr1)))).mpr
  rw [mul_comm (geoSecond K r), capped_second_identity K r hr hr1.le]

/-- Actual dyadic rounding: if the prior capacity is m and chosen
index j, then the least next lag is floor(m/2)-floor(j/2).
A new excess e contributes exactly e to that lag. -/
theorem dyadic_lag_step (m j e : ℕ) (hj : j ≤ m) (he : e ≤ j/2) :
    (↑(m/2-(j/2-e)) : ℝ) ≤ ((↑(m-j) : ℝ)+1)/2+(e : ℝ) := by
  have hn : 2*(m/2-(j/2-e)) ≤ m-j+1+2*e := by omega
  have hc : (2 : ℝ)*(↑(m/2-(j/2-e)) : ℝ) ≤
      (↑(m-j) : ℝ)+1+2*(e : ℝ) := by exact_mod_cast hn
  linarith

structure LagDatum where
  weight : ℝ
  excess : ℝ
  lag : ℝ

def admissible : ℝ → List LagDatum → Prop
  | _, [] => True
  | p, s::ss => 0 ≤ s.weight ∧ s.lag ≤ (p+1)/2+s.excess ∧ admissible s.lag ss

def charge : List LagDatum → ℝ
  | [] => 0
  | s::ss => s.weight + charge ss/2

def lagSum : List LagDatum → ℝ
  | [] => 0
  | s::ss => s.weight*s.lag + lagSum ss

/-- Sum of each nonnegative excess times its exact backward charge,
plus the deterministic half-unit rounding payments. -/
def chargedExcess : List LagDatum → ℝ
  | [] => 0
  | s::ss => charge (s::ss)*(1/2+s.excess) + chargedExcess ss

theorem charge_nonneg (ss : List LagDatum) (p : ℝ) (h : admissible p ss) :
    0 ≤ charge ss := by
  induction ss generalizing p with
  | nil => simp [charge]
  | cons s ss ih =>
    exact add_nonneg h.1 (div_nonneg (ih s.lag h.2.2) (by norm_num))

/-- The actual weighted lag sum is bounded by the same backward
coefficients used in the modulus-reweighted phase certificate. -/
theorem weighted_lag_payment (ss : List LagDatum) (p : ℝ)
    (h : admissible p ss) :
    lagSum ss ≤ charge ss*p/2+chargedExcess ss := by
  induction ss generalizing p with
  | nil => simp [lagSum, charge, chargedExcess]
  | cons s ss ih =>
    have htail := ih s.lag h.2.2
    have hc := charge_nonneg (s::ss) p h
    change s.weight*s.lag+lagSum ss ≤
      charge (s::ss)*p/2+
        (charge (s::ss)*(1/2+s.excess)+chargedExcess ss)
    calc
      _ ≤ s.weight*s.lag+(charge ss*s.lag/2+chargedExcess ss) :=
        add_le_add_left htail _
      _ = charge (s::ss)*s.lag+chargedExcess ss := by simp only [charge]; ring
      _ ≤ charge (s::ss)*((p+1)/2+s.excess)+chargedExcess ss :=
        add_le_add_right (mul_le_mul_of_nonneg_left h.2.1 hc) _
      _ = _ := by ring

/-- At the root there is no previous dyadic rounding: l_0=e_0.
This sharper variant avoids charging an artificial root half-unit. -/
theorem root_weighted_lag_payment (s : LagDatum) (ss : List LagDatum)
    (hroot : s.lag=s.excess) (h : admissible s.lag ss) :
    lagSum (s::ss) ≤ charge (s::ss)*s.excess+chargedExcess ss := by
  have ht := weighted_lag_payment ss s.lag h
  change s.weight*s.lag+lagSum ss ≤ _
  calc
    _ ≤ s.weight*s.lag+(charge ss*s.lag/2+chargedExcess ss) :=
      add_le_add_left ht _
    _ = _ := by rw [hroot]; simp only [charge]; ring

end

#print axioms capped_mean_formula
#print axioms capped_second_formula
#print axioms dyadic_lag_step
#print axioms weighted_lag_payment
#print axioms root_weighted_lag_payment

end Swarm.BBFM7.PhaseDomination
