import Mathlib.Tactic

/-!
Finite transfer adjoint with an arbitrary signed additive payoff.
No convergence, monotonicity, or probabilistic independence is needed.
The endpoint weight is retained exactly through reversal.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FiniteTransferAdjoint

noncomputable section

def walk (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (H : ℕ → ℝ → ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, j, x => H j x
  | n+1, t, i, x =>
    ∑ j ∈ range (K+1), E t i j *
      walk K E B H n (t+1) j (x+B (t+1)*(j:ℝ))

theorem walk_sum {α : Type*} (s : Finset α) (K : ℕ)
    (E : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℝ) (H : α → ℕ → ℝ → ℝ)
    (n t i : ℕ) (x : ℝ) :
    walk K E B (fun j y => ∑ a ∈ s, H a j y) n t i x =
      ∑ a ∈ s, walk K E B (H a) n t i x := by
  induction n generalizing t i x with
  | zero => rfl
  | succ n ih =>
    simp only [walk, ih, Finset.mul_sum]
    exact Finset.sum_comm

theorem walk_scale (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (H : ℕ → ℝ → ℝ) (c : ℝ) (n t i : ℕ) (x : ℝ) :
    walk K E B (fun j y => c*H j y) n t i x =
      c*walk K E B H n t i x := by
  induction n generalizing t i x with
  | zero => rfl
  | succ n ih =>
    simp only [walk, ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Peel off the last, rather than the first, transfer. -/
theorem walk_last (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (H : ℕ → ℝ → ℝ) (n t i : ℕ) (x : ℝ) :
    walk K E B H (n+1) t i x =
      walk K E B (fun j y => ∑ k ∈ range (K+1),
        E (t+n) j k * H k (y+B (t+n+1)*(k:ℝ))) n t i x := by
  induction n generalizing t i x with
  | zero => simp [walk]
  | succ n ih =>
    change (∑ j ∈ range (K+1), E t i j *
        walk K E B H (n+1) (t+1) j (x+B (t+1)*(j:ℝ))) =
      ∑ j ∈ range (K+1), E t i j *
        walk K E B (fun u y => ∑ k ∈ range (K+1),
          E (t+(n+1)) u k * H k (y+B (t+(n+1)+1)*(k:ℝ)))
          n (t+1) j (x+B (t+1)*(j:ℝ))
    apply Finset.sum_congr rfl
    intro j _
    rw [ih (t+1) j (x+B (t+1)*(j:ℝ))]
    rw [show t+1+n=t+(n+1) by omega]

def forwardTotal (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ) (B root G : ℕ → ℝ)
    (F : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (K+1), root i *
    walk K E B (fun j y => G j*F y) n 0 i (x+B 0*(i:ℝ))

def reverse (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ) (B root : ℕ → ℝ)
    (F : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, j, x => root j*F (x+B 0*(j:ℝ))
  | n+1, j, x => ∑ i ∈ range (K+1), E n i j *
      reverse K E B root F n i (x+B (n+1)*(j:ℝ))

theorem reverse_translate (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ)
    (B root : ℕ → ℝ) (F : ℝ → ℝ) (c : ℝ) (n j : ℕ) (x : ℝ) :
    reverse K E B root (fun y => F (y+c)) n j x =
      reverse K E B root F n j (x+c) := by
  induction n generalizing j x with
  | zero =>
    simp only [reverse]
    rw [show x+B 0*(j:ℝ)+c=x+c+B 0*(j:ℝ) by ring]
  | succ n ih =>
    simp only [reverse]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    rw [show x+B (n+1)*(j:ℝ)+c=x+c+B (n+1)*(j:ℝ) by ring]

theorem forward_last (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ)
    (B root G : ℕ → ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    forwardTotal K E B root G F (n+1) x =
      ∑ j ∈ range (K+1), G j *
        forwardTotal K E B root (fun k => E n k j)
          (fun y => F (y+B (n+1)*(j:ℝ))) n x := by
  have hw (i : ℕ) :
      walk K E B (fun j y => G j*F y) (n+1) 0 i (x+B 0*(i:ℝ)) =
        ∑ j ∈ range (K+1), G j *
          walk K E B (fun k y => E n k j * F (y+B (n+1)*(j:ℝ)))
            n 0 i (x+B 0*(i:ℝ)) := by
    rw [walk_last]
    simp only [Nat.zero_add]
    rw [walk_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← walk_scale]
    apply congrArg (fun H : ℕ → ℝ → ℝ =>
      walk K E B H n 0 i (x+B 0*(i:ℝ)))
    funext k y
    ring
  unfold forwardTotal
  simp only [hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact finite reordering, for every terminal function and every signed
payoff. The proof performs only adjacent finite-sum interchanges. -/
theorem forward_reverse (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ)
    (B root G : ℕ → ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    forwardTotal K E B root G F n x =
      ∑ j ∈ range (K+1), G j*reverse K E B root F n j x := by
  induction n generalizing G F x with
  | zero =>
    simp only [forwardTotal, walk, reverse]
    apply Finset.sum_congr rfl
    intro j _
    ring
  | succ n ih =>
    rw [forward_last]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    simp only [reverse, reverse_translate]

def rowProd (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => C 0
  | n+1 => rowProd C n*C (n+1)

/-- Pull one path-independent scalar out of each transfer level. -/
theorem reverse_scale (K : ℕ) (E : ℕ → ℕ → ℕ → ℝ)
    (B root C : ℕ → ℝ) (F : ℝ → ℝ) (n j : ℕ) (x : ℝ) :
    reverse K (fun t i k => C (t+1)*E t i k) B
        (fun i => C 0*root i) F n j x =
      rowProd C n*reverse K E B root F n j x := by
  induction n generalizing j x with
  | zero => simp only [reverse, rowProd]; ring
  | succ n ih =>
    simp only [reverse, rowProd, ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

end

#print axioms forward_reverse
#print axioms reverse_scale

end Swarm.BBFM7.FiniteTransferAdjoint
