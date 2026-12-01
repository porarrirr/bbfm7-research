import Swarm.Contributions.BBFM7CompositionEdge

/-!
Keep the negative square in the exact unnormalized variance identity.
This removes the need for a separate lower bound for the first moment.
-/

namespace Swarm.BBFM7.CompositionSquarePayment

set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Completion of the square, without dividing by the source mass.
The hypothesis is a single scalar payment; no lower bound on J is used. -/
theorem square_payment (k eta A J J2 E W Q : ℚ)
    (hk : 0 ≤ k) (hc : 0 < k+1-eta) (hA : 0 ≤ A)
    (hid : E = J2-2*J+A) (hE : E ≤ A*W)
    (hp : (k+1-eta)*(k*W+(k+1)*Q) ≤ k*(1-eta)) :
    k*A*J2+(k+1)*A^2*Q ≤ (k+1-eta)*J^2 := by
  let c := k+1-eta
  have hc' : 0 < c := hc
  have h1 : A*J2 ≤ 2*A*J-A^2+A^2*W := by
    have h := mul_le_mul_of_nonneg_left hE hA
    rw [hid] at h
    nlinarith only [h]
  have h2 : k*A*J2+(k+1)*A^2*Q ≤
      2*k*A*J-k*A^2+(k*W+(k+1)*Q)*A^2 := by
    have h := mul_le_mul_of_nonneg_left h1 hk
    nlinarith only [h]
  apply (mul_le_mul_iff_right₀ hc').mp
  calc
    _ ≤ c*(2*k*A*J-k*A^2+(k*W+(k+1)*Q)*A^2) :=
      mul_le_mul_of_nonneg_left h2 hc'.le
    _ = c*(2*k*A*J-k*A^2)+(c*(k*W+(k+1)*Q))*A^2 := by ring
    _ ≤ c*(2*k*A*J-k*A^2)+(k*(1-eta))*A^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hp (sq_nonneg A)) _
    _ = 2*c*k*A*J-(k*A)^2 := by dsimp [c]; ring
    _ ≤ c*((k+1-eta)*J^2) := by
      change 2*c*k*A*J-(k*A)^2 ≤ c*(c*J^2)
      nlinarith only [sq_nonneg (c*J-k*A)]

/-- Stronger fixed-index payment with no mean deficit sum. -/
def SquareBudget (k : ℕ) : Prop :=
  ((k:ℚ)+1-3/20)*((k:ℚ)*CompositionEdge.varianceBudget 2048 k+
    ((k:ℚ)+1)*CompositionEdge.boundary 2048 k) ≤ (k:ℚ)*(1-3/20)

instance (k : ℕ) : Decidable (SquareBudget k) := by
  unfold SquareBudget
  infer_instance

theorem fixed2048 (k : ℕ) (hk : 4 ≤ k) (hK : k ≤ 99) :
    SquareBudget k := by
  interval_cases k <;> decide +kernel

end Swarm.BBFM7.CompositionSquarePayment

#print axioms Swarm.BBFM7.CompositionSquarePayment.square_payment
#print axioms Swarm.BBFM7.CompositionSquarePayment.fixed2048
