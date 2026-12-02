import BBFM.Binary.Results
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
A composition-count rather than word-count bound for products of
coefficientwise [0,1] columns. The rational budget is for a stronger
direct-source edge proof, detailed in the companion research note.
No source-level edge theorem is claimed here.
-/

open Polynomial Finset
namespace Swarm.BBFM7.CompositionEdge

set_option maxHeartbeats 0
set_option maxRecDepth 10000

lemma sum_multichoose (m k : ℕ) :
    (∑ i ∈ range (k+1), m.multichoose i) = (m+1).multichoose k := by
  rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
  rw [show m+1+k-1=k+m by omega]
  exact (Nat.choose_symm_add (a := k) (b := m)).symm

/-- Appending one nonnegative 0/1-coefficient column costs one
composition variable, not one arbitrary letter per degree. -/
theorem append_column (P Q : ℤ[X]) (m : ℕ)
    (hP : ∀ i, 0 ≤ P.coeff i ∧ P.coeff i ≤ (m.multichoose i : ℤ))
    (hQ : ∀ i, 0 ≤ Q.coeff i ∧ Q.coeff i ≤ 1) :
    ∀ k, 0 ≤ (P*Q).coeff k ∧
      (P*Q).coeff k ≤ ((m+1).multichoose k : ℤ) := by
  intro k
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  constructor
  · exact sum_nonneg (fun i _ => mul_nonneg (hP i).1 (hQ (k-i)).1)
  · calc
      _ ≤ ∑ i ∈ range (k+1), (m.multichoose i : ℤ)*1 := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul (hP i).2 (hQ (k-i)).2 (hQ (k-i)).1 (by positivity)
      _ = _ := by
        simp only [mul_one]
        exact_mod_cast sum_multichoose m k

theorem columns_bound (ps : List ℤ[X])
    (hp : ∀ P ∈ ps, ∀ k, 0 ≤ P.coeff k ∧ P.coeff k ≤ 1) :
    ∀ k, 0 ≤ ps.prod.coeff k ∧
      ps.prod.coeff k ≤ (ps.length.multichoose k : ℤ) := by
  induction ps with
  | nil =>
    intro k
    cases k with
    | zero => simp
    | succ n => simp [coeff_one]
  | cons P ps ih =>
    rw [List.prod_cons, List.length_cons, mul_comm P]
    exact append_column ps.prod P ps.length
      (ih (fun Q hQ => hp Q (by simp [hQ]))) (hp P (by simp))

/-- General unnormalized first-moment lower estimate. Unlike a
leading-slice-only estimate, it charges the deficit on each slice. -/
theorem mean_of_deficits {ι : Type*} (s : Finset ι)
    (w u d : ι → ℚ) (a D : ℚ)
    (hpoint : ∀ i ∈ s, (1-a)*w i ≤ w i*u i+d i)
    (hdeficit : ∑ i ∈ s, d i ≤ D*(∑ i ∈ s, w i)) :
    (1-a-D)*(∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i*u i := by
  have h := sum_le_sum hpoint
  rw [← mul_sum, sum_add_distrib] at h
  linarith only [h, hdeficit, show (1-a-D)*(∑ i ∈ s, w i) =
    (1-a)*(∑ i ∈ s, w i)-D*(∑ i ∈ s, w i) by ring]

/-- Exact reverse bound for leading sums at adjacent degrees. -/
def reverseRatio (m r : ℕ) : ℚ :=
  if r = 1 then 1/(m : ℚ)
  else (r : ℚ)^2 / (((r : ℚ)-1)*(2*(m : ℚ)-(r : ℚ)))

/-- A single occupied-slice envelope. Each adjacent reverse ratio uses
its own degree; the composition count is updated by its exact recurrence.
Only 2*l ≤ r is used in the certificate. -/
def weight (m r : ℕ) : ℕ → ℚ
  | 0 => 1
  | l+1 => weight m r l * (((m : ℚ)+l)/((l : ℚ)+1)) *
    reverseRatio m (r-2*l) * reverseRatio m (r-2*l-1)

def rsum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => rsum f n + f n

def gap (k l : ℕ) : ℚ := (k : ℚ)-2*(l : ℚ)
def a (m k : ℕ) : ℚ := ((k : ℚ)-1)/(2*(m : ℚ))
def meanLower (m k : ℕ) : ℚ :=
  1-a m k-rsum (fun l => weight m (k-1) l * (k : ℚ)/(gap k l)^2)
    ((k-1)/2+1)
def boundary (m k : ℕ) : ℚ := weight m (k+1) ((k+1)/2)
def varianceTerm (m k l : ℕ) : ℚ :=
  weight m (k-1) l *
    (2/(gap k l*(gap k l+1)) + 2*a m k/gap k l+(a m k)^2+
      4*(l : ℚ)^2/(k : ℚ)^2) /
    (1-2*(l : ℚ)/(k : ℚ))^2
def varianceBudget (m k : ℕ) : ℚ := rsum (varianceTerm m k) ((k-1)/2+1)
def Budget (m k : ℕ) : Prop :=
  0 < meanLower m k ∧
    (k : ℚ)*varianceBudget m k+((k : ℚ)+1)*boundary m k
      ≤ (31/32)*(meanLower m k)^2
instance (m k : ℕ) : Decidable (Budget m k) := by
  unfold Budget
  infer_instance

/-- Closed arithmetic candidates: no external rational comparison premise. -/
theorem fixed512 (k : ℕ) (hk : 4 ≤ k) (hK : k ≤ 39) :
    Budget 512 k := by
  interval_cases k <;> decide +kernel

theorem fixed1024 (k : ℕ) (hk : 4 ≤ k) (hK : k ≤ 63) :
    Budget 1024 k := by
  interval_cases k <;> decide +kernel

theorem fixed2048 (k : ℕ) (hk : 4 ≤ k) (hK : k ≤ 99) :
    Budget 2048 k := by
  interval_cases k <;> decide +kernel

end Swarm.BBFM7.CompositionEdge

#print axioms Swarm.BBFM7.CompositionEdge.columns_bound
#print axioms Swarm.BBFM7.CompositionEdge.mean_of_deficits
#print axioms Swarm.BBFM7.CompositionEdge.fixed2048
