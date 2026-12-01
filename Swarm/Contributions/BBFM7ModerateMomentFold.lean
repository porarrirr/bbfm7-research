import Swarm.Contributions.BBFM7SingleGeometricLedger
import Swarm.Contributions.BBFM7SingleGeometricTransport

/-! Exact semantics of the original momentAt fold. The nine possible prefix
depths are the ones already in the evaluator, not a new tilt/row mesh. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateMomentFold
open SingleGeometricLedger SingleGeometricTransport
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def optStep {α β γ : Type} (box : β → Option γ) (step : α → β → γ → α)
    (a : Option α) (i : β) : Option α := do
  let x ← a
  let b ← box i
  pure (step x i b)

theorem fold_none {α β γ : Type} (box : β → Option γ)
    (step : α → β → γ → α) (xs : List β) :
    xs.foldl (optStep box step) none = none := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact ih

theorem fold_boxes {α β γ : Type} (box : β → Option γ)
    (step : α → β → γ → α) (xs : List β) (a : Option α) (out : α)
    (hs : xs.foldl (optStep box step) a = some out) :
    ∀ i ∈ xs, ∃ b, box i = some b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | none => rw [fold_none] at hs; contradiction
    | some a =>
      cases hx : box x with
      | none =>
        have he : optStep box step (some a) x = none := by
          unfold optStep
          rw [hx]
          rfl
        rw [List.foldl_cons, he, fold_none] at hs
        contradiction
      | some b =>
        have he : optStep box step (some a) x = some (step a x b) := by
          unfold optStep
          rw [hx]
          rfl
        rw [List.foldl_cons, he] at hs
        intro i hi
        rcases List.mem_cons.mp hi with hi | hi
        · subst i
          exact ⟨b,hx⟩
        · exact ih _ hs i hi

theorem fold_eq {α β γ : Type} (box : β → Option γ)
    (step : α → β → γ → α) (xs : List β) (a : α) (b : β → γ)
    (hb : ∀ i ∈ xs, box i = some (b i)) :
    xs.foldl (optStep box step) (some a) =
      some (xs.foldl (fun x i => step x i (b i)) a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    have he : optStep box step (some a) i = some (step a i (b i)) := by
      unfold optStep
      rw [hb i List.mem_cons_self]
      rfl
    rw [List.foldl_cons, he, List.foldl_cons]
    exact ih _ (fun j hj => hb j (List.mem_cons_of_mem _ hj))

def preInit (W : ℕ → ℚ) (h : ℕ) : ℚ :=
  sumQ ((List.range h).map (fun i => W i*(1-1/(2:ℚ)^i)))

def preCoef (W : ℕ → ℚ) (h i : ℕ) : ℚ :=
  sumQ ((List.range (h-i)).map (fun j => W (i+j)/(2:ℚ)^j))

def preStep (W : ℕ → ℚ) (h : ℕ) (a : ℚ × ℚ) (i : ℕ)
    (b : MomentBox) : ℚ × ℚ :=
  let c := preCoef W h i
  (a.1+c*b.meanHi,a.2+c*c*b.varHi)

def preFold (rs : List Row) (ms : List (Option MomentBox)) (h : ℕ) :
    Option (ℚ × ℚ) :=
  let W := fun i => (rs.getD i default).B
  (List.range h).foldl (optStep (fun i => ms.getD i none) (preStep W h))
    (some (preInit W h,0))

def prePure (W : ℕ → ℚ) (b : ℕ → MomentBox) (h : ℕ) : ℚ × ℚ :=
  (List.range h).foldl (fun a i => preStep W h a i (b i)) (preInit W h,0)

def tailFold (rs : List Row) (M : ℕ) (U : Option ℕ) (h : ℕ) : ℚ × ℚ :=
  (rs.drop h).foldl (fun acc r =>
    let p := tailPayment M U r
    (acc.1+p.1,acc.2+p.2)) (1/10^9,1/10^9)

def roundQ (mv tail : ℚ × ℚ) (S : ℚ) (M : ℕ) : ℚ :=
  up ((su (mv.2+(max 0 (mv.1-S))^2)/sl M+tail.1)^2)

def roundP (mv tail : ℚ × ℚ) (S : ℚ) (M : ℕ) : ℚ :=
  up ((su (mv.2+(mv.1-S)^2)+(mv.1-S))/(2*sl M)+tail.2)

def finish (mv tail : ℚ × ℚ) (S : ℚ) (M : ℕ) : Option (ℚ × ℚ) :=
  if 0≤mv.2 ∧ 0≤roundQ mv tail S M ∧ 0≤roundP mv tail S M then
    some (roundQ mv tail S M,roundP mv tail S M)
  else none

theorem momentAt_eq (rs : List Row) (ms : List (Option MomentBox)) (S : ℚ)
    (M : ℕ) (U : Option ℕ) (h : ℕ) :
    momentAt rs ms S M U h =
      (preFold rs ms h).bind (fun mv => finish mv (tailFold rs M U h) S M) := rfl

lemma row_lookup (lo hi : ℚ) (i : ℕ) (hi9 : i < 9) :
    (rows lo hi).getD i default = row lo hi i := by
  interval_cases i
  all_goals rfl

lemma comparison_lookup (lo hi : ℚ) (U : Option ℕ) (i : ℕ) (hi9 : i < 9) :
    (comparisonMoments (rows lo hi) U).getD i none =
      momentBox (row lo hi i).rho (U.map (fun N => N/2^i)) := by
  interval_cases i
  all_goals rfl

/-- Exact algebraic identity between the fold accumulator and the recursive
comparison mean and variance. In the mean, preInit pays the forced affine
half-step: the coefficient of W_j is 1-2^(-j). -/
theorem prePure_state (W : ℕ → ℚ) (b : ℕ → MomentBox) (h : ℕ) (hh : h ≤ 9) :
    let a := prePure W b h
    let C : ℕ → ℝ := fun i => if i<h then (W i:ℝ) else 0
    (a.1:ℝ) = meanUpper h C (fun i => (b i).meanHi) ∧
    (a.2:ℝ) = varUpper h C (fun i => (b i).varHi) := by
  interval_cases h
  · constructor <;> rfl
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + ((0:ℚ) + W 0/(2:ℚ)^0)*(b 0).meanHi:ℚ):ℝ) = ((0:ℝ)+(0:ℝ)/2+((W 0:ℝ)+(0:ℝ)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0)*((0:ℚ) + W 0/(2:ℚ)^0)*(b 0).varHi:ℚ):ℝ) = ((0:ℝ)+((W 0:ℝ)+(0:ℝ)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + W 1*(1-1/(2:ℚ)^1) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1)*(b 0).meanHi + ((0:ℚ) + W 1/(2:ℚ)^0)*(b 1).meanHi:ℚ):ℝ) = (((0:ℝ)+(0:ℝ)/2+((W 1:ℝ)+(0:ℝ)/2)*((b 1).meanHi:ℝ))+((W 1:ℝ)+(0:ℝ)/2)/2+((W 0:ℝ)+((W 1:ℝ)+(0:ℝ)/2)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1)*((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1)*(b 0).varHi + ((0:ℚ) + W 1/(2:ℚ)^0)*((0:ℚ) + W 1/(2:ℚ)^0)*(b 1).varHi:ℚ):ℝ) = (((0:ℝ)+((W 1:ℝ)+(0:ℝ)/2)^2*((b 1).varHi:ℝ))+((W 0:ℝ)+((W 1:ℝ)+(0:ℝ)/2)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + W 1*(1-1/(2:ℚ)^1) + W 2*(1-1/(2:ℚ)^2) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2)*(b 0).meanHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1)*(b 1).meanHi + ((0:ℚ) + W 2/(2:ℚ)^0)*(b 2).meanHi:ℚ):ℝ) = ((((0:ℝ)+(0:ℝ)/2+((W 2:ℝ)+(0:ℝ)/2)*((b 2).meanHi:ℝ))+((W 2:ℝ)+(0:ℝ)/2)/2+((W 1:ℝ)+((W 2:ℝ)+(0:ℝ)/2)/2)*((b 1).meanHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+(0:ℝ)/2)/2)/2+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+(0:ℝ)/2)/2)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2)*((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2)*(b 0).varHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1)*((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1)*(b 1).varHi + ((0:ℚ) + W 2/(2:ℚ)^0)*((0:ℚ) + W 2/(2:ℚ)^0)*(b 2).varHi:ℚ):ℝ) = ((((0:ℝ)+((W 2:ℝ)+(0:ℝ)/2)^2*((b 2).varHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+(0:ℝ)/2)/2)^2*((b 1).varHi:ℝ))+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+(0:ℝ)/2)/2)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + W 1*(1-1/(2:ℚ)^1) + W 2*(1-1/(2:ℚ)^2) + W 3*(1-1/(2:ℚ)^3) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3)*(b 0).meanHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2)*(b 1).meanHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1)*(b 2).meanHi + ((0:ℚ) + W 3/(2:ℚ)^0)*(b 3).meanHi:ℚ):ℝ) = (((((0:ℝ)+(0:ℝ)/2+((W 3:ℝ)+(0:ℝ)/2)*((b 3).meanHi:ℝ))+((W 3:ℝ)+(0:ℝ)/2)/2+((W 2:ℝ)+((W 3:ℝ)+(0:ℝ)/2)/2)*((b 2).meanHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+(0:ℝ)/2)/2)/2+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+(0:ℝ)/2)/2)/2)*((b 1).meanHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+(0:ℝ)/2)/2)/2)/2+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+(0:ℝ)/2)/2)/2)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3)*((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3)*(b 0).varHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2)*((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2)*(b 1).varHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1)*((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1)*(b 2).varHi + ((0:ℚ) + W 3/(2:ℚ)^0)*((0:ℚ) + W 3/(2:ℚ)^0)*(b 3).varHi:ℚ):ℝ) = (((((0:ℝ)+((W 3:ℝ)+(0:ℝ)/2)^2*((b 3).varHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+(0:ℝ)/2)/2)^2*((b 2).varHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+(0:ℝ)/2)/2)/2)^2*((b 1).varHi:ℝ))+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+(0:ℝ)/2)/2)/2)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + W 1*(1-1/(2:ℚ)^1) + W 2*(1-1/(2:ℚ)^2) + W 3*(1-1/(2:ℚ)^3) + W 4*(1-1/(2:ℚ)^4) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4)*(b 0).meanHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3)*(b 1).meanHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2)*(b 2).meanHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1)*(b 3).meanHi + ((0:ℚ) + W 4/(2:ℚ)^0)*(b 4).meanHi:ℚ):ℝ) = ((((((0:ℝ)+(0:ℝ)/2+((W 4:ℝ)+(0:ℝ)/2)*((b 4).meanHi:ℝ))+((W 4:ℝ)+(0:ℝ)/2)/2+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)*((b 3).meanHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2)*((b 2).meanHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2)/2+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2)/2)*((b 1).meanHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2)/2)/2+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4)*((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4)*(b 0).varHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3)*((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3)*(b 1).varHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2)*((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2)*(b 2).varHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1)*((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1)*(b 3).varHi + ((0:ℚ) + W 4/(2:ℚ)^0)*((0:ℚ) + W 4/(2:ℚ)^0)*(b 4).varHi:ℚ):ℝ) = ((((((0:ℝ)+((W 4:ℝ)+(0:ℝ)/2)^2*((b 4).varHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)^2*((b 3).varHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2)^2*((b 2).varHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2)/2)^2*((b 1).varHi:ℝ))+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + W 1*(1-1/(2:ℚ)^1) + W 2*(1-1/(2:ℚ)^2) + W 3*(1-1/(2:ℚ)^3) + W 4*(1-1/(2:ℚ)^4) + W 5*(1-1/(2:ℚ)^5) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5)*(b 0).meanHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4)*(b 1).meanHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3)*(b 2).meanHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2)*(b 3).meanHi + ((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1)*(b 4).meanHi + ((0:ℚ) + W 5/(2:ℚ)^0)*(b 5).meanHi:ℚ):ℝ) = (((((((0:ℝ)+(0:ℝ)/2+((W 5:ℝ)+(0:ℝ)/2)*((b 5).meanHi:ℝ))+((W 5:ℝ)+(0:ℝ)/2)/2+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)*((b 4).meanHi:ℝ))+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)*((b 3).meanHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2)*((b 2).meanHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2)/2+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)*((b 1).meanHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5)*((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5)*(b 0).varHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4)*((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4)*(b 1).varHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3)*((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3)*(b 2).varHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2)*((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2)*(b 3).varHi + ((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1)*((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1)*(b 4).varHi + ((0:ℚ) + W 5/(2:ℚ)^0)*((0:ℚ) + W 5/(2:ℚ)^0)*(b 5).varHi:ℚ):ℝ) = (((((((0:ℝ)+((W 5:ℝ)+(0:ℝ)/2)^2*((b 5).varHi:ℝ))+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)^2*((b 4).varHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)^2*((b 3).varHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2)^2*((b 2).varHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)^2*((b 1).varHi:ℝ))+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + W 1*(1-1/(2:ℚ)^1) + W 2*(1-1/(2:ℚ)^2) + W 3*(1-1/(2:ℚ)^3) + W 4*(1-1/(2:ℚ)^4) + W 5*(1-1/(2:ℚ)^5) + W 6*(1-1/(2:ℚ)^6) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6)*(b 0).meanHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5)*(b 1).meanHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4)*(b 2).meanHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3)*(b 3).meanHi + ((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2)*(b 4).meanHi + ((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1)*(b 5).meanHi + ((0:ℚ) + W 6/(2:ℚ)^0)*(b 6).meanHi:ℚ):ℝ) = ((((((((0:ℝ)+(0:ℝ)/2+((W 6:ℝ)+(0:ℝ)/2)*((b 6).meanHi:ℝ))+((W 6:ℝ)+(0:ℝ)/2)/2+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)*((b 5).meanHi:ℝ))+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)*((b 4).meanHi:ℝ))+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)*((b 3).meanHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)*((b 2).meanHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)*((b 1).meanHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6)*((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6)*(b 0).varHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5)*((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5)*(b 1).varHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4)*((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4)*(b 2).varHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3)*((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3)*(b 3).varHi + ((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2)*((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2)*(b 4).varHi + ((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1)*((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1)*(b 5).varHi + ((0:ℚ) + W 6/(2:ℚ)^0)*((0:ℚ) + W 6/(2:ℚ)^0)*(b 6).varHi:ℚ):ℝ) = ((((((((0:ℝ)+((W 6:ℝ)+(0:ℝ)/2)^2*((b 6).varHi:ℝ))+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)^2*((b 5).varHi:ℝ))+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)^2*((b 4).varHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)^2*((b 3).varHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)^2*((b 2).varHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)^2*((b 1).varHi:ℝ))+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + W 1*(1-1/(2:ℚ)^1) + W 2*(1-1/(2:ℚ)^2) + W 3*(1-1/(2:ℚ)^3) + W 4*(1-1/(2:ℚ)^4) + W 5*(1-1/(2:ℚ)^5) + W 6*(1-1/(2:ℚ)^6) + W 7*(1-1/(2:ℚ)^7) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6 + W 7/(2:ℚ)^7)*(b 0).meanHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5 + W 7/(2:ℚ)^6)*(b 1).meanHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4 + W 7/(2:ℚ)^5)*(b 2).meanHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3 + W 7/(2:ℚ)^4)*(b 3).meanHi + ((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2 + W 7/(2:ℚ)^3)*(b 4).meanHi + ((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1 + W 7/(2:ℚ)^2)*(b 5).meanHi + ((0:ℚ) + W 6/(2:ℚ)^0 + W 7/(2:ℚ)^1)*(b 6).meanHi + ((0:ℚ) + W 7/(2:ℚ)^0)*(b 7).meanHi:ℚ):ℝ) = (((((((((0:ℝ)+(0:ℝ)/2+((W 7:ℝ)+(0:ℝ)/2)*((b 7).meanHi:ℝ))+((W 7:ℝ)+(0:ℝ)/2)/2+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)*((b 6).meanHi:ℝ))+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)*((b 5).meanHi:ℝ))+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)*((b 4).meanHi:ℝ))+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)*((b 3).meanHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)*((b 2).meanHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)*((b 1).meanHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6 + W 7/(2:ℚ)^7)*((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6 + W 7/(2:ℚ)^7)*(b 0).varHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5 + W 7/(2:ℚ)^6)*((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5 + W 7/(2:ℚ)^6)*(b 1).varHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4 + W 7/(2:ℚ)^5)*((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4 + W 7/(2:ℚ)^5)*(b 2).varHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3 + W 7/(2:ℚ)^4)*((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3 + W 7/(2:ℚ)^4)*(b 3).varHi + ((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2 + W 7/(2:ℚ)^3)*((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2 + W 7/(2:ℚ)^3)*(b 4).varHi + ((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1 + W 7/(2:ℚ)^2)*((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1 + W 7/(2:ℚ)^2)*(b 5).varHi + ((0:ℚ) + W 6/(2:ℚ)^0 + W 7/(2:ℚ)^1)*((0:ℚ) + W 6/(2:ℚ)^0 + W 7/(2:ℚ)^1)*(b 6).varHi + ((0:ℚ) + W 7/(2:ℚ)^0)*((0:ℚ) + W 7/(2:ℚ)^0)*(b 7).varHi:ℚ):ℝ) = (((((((((0:ℝ)+((W 7:ℝ)+(0:ℝ)/2)^2*((b 7).varHi:ℝ))+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)^2*((b 6).varHi:ℝ))+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)^2*((b 5).varHi:ℝ))+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)^2*((b 4).varHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)^2*((b 3).varHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)^2*((b 2).varHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)^2*((b 1).varHi:ℝ))+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring
  · constructor
    · change (((0:ℚ) + W 0*(1-1/(2:ℚ)^0) + W 1*(1-1/(2:ℚ)^1) + W 2*(1-1/(2:ℚ)^2) + W 3*(1-1/(2:ℚ)^3) + W 4*(1-1/(2:ℚ)^4) + W 5*(1-1/(2:ℚ)^5) + W 6*(1-1/(2:ℚ)^6) + W 7*(1-1/(2:ℚ)^7) + W 8*(1-1/(2:ℚ)^8) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6 + W 7/(2:ℚ)^7 + W 8/(2:ℚ)^8)*(b 0).meanHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5 + W 7/(2:ℚ)^6 + W 8/(2:ℚ)^7)*(b 1).meanHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4 + W 7/(2:ℚ)^5 + W 8/(2:ℚ)^6)*(b 2).meanHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3 + W 7/(2:ℚ)^4 + W 8/(2:ℚ)^5)*(b 3).meanHi + ((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2 + W 7/(2:ℚ)^3 + W 8/(2:ℚ)^4)*(b 4).meanHi + ((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1 + W 7/(2:ℚ)^2 + W 8/(2:ℚ)^3)*(b 5).meanHi + ((0:ℚ) + W 6/(2:ℚ)^0 + W 7/(2:ℚ)^1 + W 8/(2:ℚ)^2)*(b 6).meanHi + ((0:ℚ) + W 7/(2:ℚ)^0 + W 8/(2:ℚ)^1)*(b 7).meanHi + ((0:ℚ) + W 8/(2:ℚ)^0)*(b 8).meanHi:ℚ):ℝ) = ((((((((((0:ℝ)+(0:ℝ)/2+((W 8:ℝ)+(0:ℝ)/2)*((b 8).meanHi:ℝ))+((W 8:ℝ)+(0:ℝ)/2)/2+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)*((b 7).meanHi:ℝ))+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)*((b 6).meanHi:ℝ))+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)*((b 5).meanHi:ℝ))+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)*((b 4).meanHi:ℝ))+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)*((b 3).meanHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)*((b 2).meanHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2)*((b 1).meanHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2)/2+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2)/2)*((b 0).meanHi:ℝ))
      push_cast
      ring
    · change (((0:ℚ) + ((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6 + W 7/(2:ℚ)^7 + W 8/(2:ℚ)^8)*((0:ℚ) + W 0/(2:ℚ)^0 + W 1/(2:ℚ)^1 + W 2/(2:ℚ)^2 + W 3/(2:ℚ)^3 + W 4/(2:ℚ)^4 + W 5/(2:ℚ)^5 + W 6/(2:ℚ)^6 + W 7/(2:ℚ)^7 + W 8/(2:ℚ)^8)*(b 0).varHi + ((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5 + W 7/(2:ℚ)^6 + W 8/(2:ℚ)^7)*((0:ℚ) + W 1/(2:ℚ)^0 + W 2/(2:ℚ)^1 + W 3/(2:ℚ)^2 + W 4/(2:ℚ)^3 + W 5/(2:ℚ)^4 + W 6/(2:ℚ)^5 + W 7/(2:ℚ)^6 + W 8/(2:ℚ)^7)*(b 1).varHi + ((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4 + W 7/(2:ℚ)^5 + W 8/(2:ℚ)^6)*((0:ℚ) + W 2/(2:ℚ)^0 + W 3/(2:ℚ)^1 + W 4/(2:ℚ)^2 + W 5/(2:ℚ)^3 + W 6/(2:ℚ)^4 + W 7/(2:ℚ)^5 + W 8/(2:ℚ)^6)*(b 2).varHi + ((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3 + W 7/(2:ℚ)^4 + W 8/(2:ℚ)^5)*((0:ℚ) + W 3/(2:ℚ)^0 + W 4/(2:ℚ)^1 + W 5/(2:ℚ)^2 + W 6/(2:ℚ)^3 + W 7/(2:ℚ)^4 + W 8/(2:ℚ)^5)*(b 3).varHi + ((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2 + W 7/(2:ℚ)^3 + W 8/(2:ℚ)^4)*((0:ℚ) + W 4/(2:ℚ)^0 + W 5/(2:ℚ)^1 + W 6/(2:ℚ)^2 + W 7/(2:ℚ)^3 + W 8/(2:ℚ)^4)*(b 4).varHi + ((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1 + W 7/(2:ℚ)^2 + W 8/(2:ℚ)^3)*((0:ℚ) + W 5/(2:ℚ)^0 + W 6/(2:ℚ)^1 + W 7/(2:ℚ)^2 + W 8/(2:ℚ)^3)*(b 5).varHi + ((0:ℚ) + W 6/(2:ℚ)^0 + W 7/(2:ℚ)^1 + W 8/(2:ℚ)^2)*((0:ℚ) + W 6/(2:ℚ)^0 + W 7/(2:ℚ)^1 + W 8/(2:ℚ)^2)*(b 6).varHi + ((0:ℚ) + W 7/(2:ℚ)^0 + W 8/(2:ℚ)^1)*((0:ℚ) + W 7/(2:ℚ)^0 + W 8/(2:ℚ)^1)*(b 7).varHi + ((0:ℚ) + W 8/(2:ℚ)^0)*((0:ℚ) + W 8/(2:ℚ)^0)*(b 8).varHi:ℚ):ℝ) = ((((((((((0:ℝ)+((W 8:ℝ)+(0:ℝ)/2)^2*((b 8).varHi:ℝ))+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)^2*((b 7).varHi:ℝ))+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)^2*((b 6).varHi:ℝ))+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)^2*((b 5).varHi:ℝ))+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)^2*((b 4).varHi:ℝ))+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)^2*((b 3).varHi:ℝ))+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)^2*((b 2).varHi:ℝ))+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2)^2*((b 1).varHi:ℝ))+((W 0:ℝ)+((W 1:ℝ)+((W 2:ℝ)+((W 3:ℝ)+((W 4:ℝ)+((W 5:ℝ)+((W 6:ℝ)+((W 7:ℝ)+((W 8:ℝ)+(0:ℝ)/2)/2)/2)/2)/2)/2)/2)/2)/2)^2*((b 0).varHi:ℝ))
      push_cast
      ring

/-- Extract the successful boxes and identify the actual accumulator. -/
theorem preFold_state (lo hi : ℚ) (U : Option ℕ) (h : ℕ) (hh : h ≤ 9)
    (mv : ℚ × ℚ)
    (hf : preFold (rows lo hi) (comparisonMoments (rows lo hi) U) h = some mv) :
    ∃ b : ℕ → MomentBox,
      (∀ i<h, momentBox (row lo hi i).rho (U.map (fun N => N/2^i)) = some (b i)) ∧
      ((mv.1:ℝ) = meanUpper h
        (fun i => if i<h then ((row lo hi i).B:ℝ) else 0) (fun i => (b i).meanHi)) ∧
      ((mv.2:ℝ) = varUpper h
        (fun i => if i<h then ((row lo hi i).B:ℝ) else 0) (fun i => (b i).varHi)) := by
  let rs := rows lo hi
  let ms := comparisonMoments rs U
  let W := fun i => (rs.getD i default).B
  let box := fun i => ms.getD i none
  let b := fun i => (box i).getD default
  change (List.range h).foldl (optStep box (preStep W h))
    (some (preInit W h,0)) = some mv at hf
  have hb : ∀ i ∈ List.range h, box i = some (b i) := by
    intro i hi'
    obtain ⟨x,hx⟩ := fold_boxes box (preStep W h) (List.range h) _ mv hf i hi'
    simp [b,hx]
  have he := fold_eq box (preStep W h) (List.range h) (preInit W h,0) b hb
  rw [hf] at he
  have hm : mv = prePure W b h := Option.some.inj he
  have hstate := prePure_state W b h hh
  have hC : (fun i => if i<h then (W i:ℝ) else 0) =
      (fun i => if i<h then ((row lo hi i).B:ℝ) else 0) := by
    funext i
    by_cases hi' : i<h
    · have hi9 : i<9 := by omega
      simp [hi',W,rs,row_lookup lo hi i hi9]
    · simp [hi']
  dsimp only at hstate
  rw [hC] at hstate
  refine ⟨b,?_,?_,?_⟩
  · intro i hi'
    have hlookup := comparison_lookup lo hi U i (by omega)
    change box i = _ at hlookup
    exact hlookup.symm.trans (hb i (List.mem_range.mpr hi'))
  · rw [hm]
    exact hstate.1
  · rw [hm]
    exact hstate.2

/-- A successful momentAt supplies an actual state, exact rounding expressions
and all needed boxes, rather than an assumed budget. -/
theorem momentAt_state (lo hi : ℚ) (M : ℕ) (U : Option ℕ) (h : ℕ)
    (hh : h ≤ 9) (q p : ℚ)
    (hs : momentAt (rows lo hi) (comparisonMoments (rows lo hi) U)
      (4/(1-lo)) M U h = some (q,p)) :
    ∃ (mv : ℚ × ℚ) (b : ℕ → MomentBox),
      (∀ i<h, momentBox (row lo hi i).rho (U.map (fun N => N/2^i)) = some (b i)) ∧
      ((mv.1:ℝ) = meanUpper h
        (fun i => if i<h then ((row lo hi i).B:ℝ) else 0) (fun i => (b i).meanHi)) ∧
      ((mv.2:ℝ) = varUpper h
        (fun i => if i<h then ((row lo hi i).B:ℝ) else 0) (fun i => (b i).varHi)) ∧
      0≤mv.2 ∧
      q=roundQ mv (tailFold (rows lo hi) M U h) (4/(1-lo)) M ∧
      p=roundP mv (tailFold (rows lo hi) M U h) (4/(1-lo)) M := by
  rw [momentAt_eq] at hs
  cases hf : preFold (rows lo hi) (comparisonMoments (rows lo hi) U) h with
  | none =>
    rw [hf] at hs
    contradiction
  | some mv =>
    rw [hf] at hs
    change finish mv (tailFold (rows lo hi) M U h) (4/(1-lo)) M = some (q,p) at hs
    obtain ⟨b,hb,hm,hv⟩ := preFold_state lo hi U h hh mv hf
    unfold finish at hs
    split at hs
    next hg =>
      have he := Option.some.inj hs
      exact ⟨mv,b,hb,hm,hv,hg.1,
        (congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
    next _ => contradiction

/-- The suffix accumulator uses precisely the remaining rows plus the
original pad, in both columns. -/
theorem tailFold_state (r : ℕ → Row) (M : ℕ) (U : Option ℕ) (h : ℕ) (hh : h ≤ 9) :
    let t := tailFold ((List.range 9).map r) M U h
    (t.1:ℝ) = (∑ j ∈ range (9-h), ((tailPayment M U (r (h+j))).1:ℝ))+1/10^9 ∧
    (t.2:ℝ) = (∑ j ∈ range (9-h), ((tailPayment M U (r (h+j))).2:ℝ))+1/10^9 := by
  interval_cases h
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 0)).1 + (tailPayment M U (r 1)).1 + (tailPayment M U (r 2)).1 + (tailPayment M U (r 3)).1 + (tailPayment M U (r 4)).1 + (tailPayment M U (r 5)).1 + (tailPayment M U (r 6)).1 + (tailPayment M U (r 7)).1 + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 0)).2 + (tailPayment M U (r 1)).2 + (tailPayment M U (r 2)).2 + (tailPayment M U (r 3)).2 + (tailPayment M U (r 4)).2 + (tailPayment M U (r 5)).2 + (tailPayment M U (r 6)).2 + (tailPayment M U (r 7)).2 + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 1)).1 + (tailPayment M U (r 2)).1 + (tailPayment M U (r 3)).1 + (tailPayment M U (r 4)).1 + (tailPayment M U (r 5)).1 + (tailPayment M U (r 6)).1 + (tailPayment M U (r 7)).1 + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 1)).2 + (tailPayment M U (r 2)).2 + (tailPayment M U (r 3)).2 + (tailPayment M U (r 4)).2 + (tailPayment M U (r 5)).2 + (tailPayment M U (r 6)).2 + (tailPayment M U (r 7)).2 + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 2)).1 + (tailPayment M U (r 3)).1 + (tailPayment M U (r 4)).1 + (tailPayment M U (r 5)).1 + (tailPayment M U (r 6)).1 + (tailPayment M U (r 7)).1 + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 2)).2 + (tailPayment M U (r 3)).2 + (tailPayment M U (r 4)).2 + (tailPayment M U (r 5)).2 + (tailPayment M U (r 6)).2 + (tailPayment M U (r 7)).2 + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 3)).1 + (tailPayment M U (r 4)).1 + (tailPayment M U (r 5)).1 + (tailPayment M U (r 6)).1 + (tailPayment M U (r 7)).1 + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 3)).2 + (tailPayment M U (r 4)).2 + (tailPayment M U (r 5)).2 + (tailPayment M U (r 6)).2 + (tailPayment M U (r 7)).2 + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 4)).1 + (tailPayment M U (r 5)).1 + (tailPayment M U (r 6)).1 + (tailPayment M U (r 7)).1 + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 4)).2 + (tailPayment M U (r 5)).2 + (tailPayment M U (r 6)).2 + (tailPayment M U (r 7)).2 + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 5)).1 + (tailPayment M U (r 6)).1 + (tailPayment M U (r 7)).1 + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 5)).2 + (tailPayment M U (r 6)).2 + (tailPayment M U (r 7)).2 + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 6)).1 + (tailPayment M U (r 7)).1 + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 6)).2 + (tailPayment M U (r 7)).2 + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 7)).1 + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 7)).2 + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ) + (tailPayment M U (r 8)).1:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ) + (tailPayment M U (r 8)).2:ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
  · constructor
    · change (((1/10^9:ℚ):ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring
    · change (((1/10^9:ℚ):ℚ):ℝ) = _
      push_cast
      norm_num [Finset.sum_range_succ]
      all_goals ring

end
#print axioms fold_boxes
#print axioms fold_eq
#print axioms prePure_state
#print axioms preFold_state
#print axioms momentAt_state
#print axioms tailFold_state
end Swarm.BBFM7.ModerateMomentFold
