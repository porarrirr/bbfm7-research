import Mathlib.Tactic

/-! Closed exact scalar budgets for the proposed 2048 direct edge.
The analytic transport to the source is detailed in the companion note. -/
namespace Swarm.BBFM7.DirectEdge2048Scalar

set_option maxHeartbeats 0
set_option maxRecDepth 10000

def R (k : ℕ) : ℚ := ((k : ℚ)+1)^2 / ((k : ℚ)*(4096-(k : ℚ)-1))
def Y (k : ℕ) : ℚ := 2048*(R k)^2
def a (k : ℕ) : ℚ := ((k : ℚ)-1)/4096
def A (k : ℕ) : ℚ := (1-Y k)*(1-1/(k : ℚ)-a k)
def B (k : ℕ) : ℚ := (Y k)^((k+1)/2)/(1-Y k)
def term (k l : ℕ) : ℚ :=
  (Y k)^l *
    (2/(((k : ℚ)-2*l)*((k : ℚ)-2*l+1)) +
      2*a k/((k : ℚ)-2*l)+(a k)^2+
      4*(l : ℚ)^2/(k : ℚ)^2) /
    (1-2*(l : ℚ)/(k : ℚ))^2
def rsum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => rsum f n + f n
def W (k : ℕ) : ℚ := rsum (term k) ((k-1)/2+1)

/-- Each of fifty closed budgets has strictly positive remaining margin.
No external numerical sign comparison is an axiom. -/
theorem fixed_budgets (k : ℕ) (hk : 4 ≤ k) (hK : k ≤ 53) :
    0 < Y k ∧ Y k < 1 ∧ 0 < A k ∧
      (k : ℚ)*W k+((k : ℚ)+1)*B k ≤ (31/32)*(A k)^2 := by
  interval_cases k <;> norm_num [W, rsum, term, A, B, Y, R, a]

end Swarm.BBFM7.DirectEdge2048Scalar

#print axioms Swarm.BBFM7.DirectEdge2048Scalar.fixed_budgets
