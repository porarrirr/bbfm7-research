import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Concrete accepted #162 central witnesses. The fields are integer inputs, not
trusted proofs. The row check independently tests the scalar and chain
conditions. The coefficient curvature replay is a separate obligation.
-/

namespace Swarm.BBFM7.CentralWitnessData

structure Witness where
  n : ℕ
  gamma : ℕ
  h8 : ℕ
  R2 : ℕ
  B : ℕ
  dp : ℕ
  dm : ℕ
  su8 : ℕ
  xi : List ℕ

def degree9 (M : ℕ) : ℕ :=
  (List.range 9).foldl (fun s i => s + 2 * (M / 2^i) * 2^i) 0

def Witness.modeAt (c : Witness) (i : ℕ) : ℕ := c.xi.getD i 0

def Witness.mid (c : Witness) : ℤ := (c.modeAt 32 : ℤ) - (c.gamma : ℤ)

def s4 (M : ℕ) (c : Witness) : ℕ :=
  2*(M+1)+8+4*(c.dm+c.gamma)^2+(7+(2*c.dp+1-2*c.gamma))^2

def CoreConditions (M : ℕ) (c : Witness) : Prop :=
  1536 ≤ c.n ∧ c.n ≤ 4096 ∧ 4 ≤ c.h8 ∧
  2 ≤ c.R2 ∧ c.R2 < 10^9 ∧ 2^16 ≤ c.B ∧ c.B ≤ 2^60 ∧
  c.xi.length = 33 ∧ 16*s4 M c ≤ c.su8^2 ∧
  (c.su8+c.h8+4)^2 ≤ 64*(c.R2-2)

instance (M : ℕ) (c : Witness) : Decidable (CoreConditions M c) := by
  unfold CoreConditions
  infer_instance

def ModeConditions (D : ℕ) (c : Witness) (i : ℕ) : Prop :=
  c.modeAt i ≤ D ∧ -(c.dm : ℤ) ≤ (c.modeAt 32 : ℤ)-(c.modeAt i : ℤ) ∧
  (c.modeAt 32 : ℤ)-(c.modeAt i : ℤ) ≤ ((32-i : ℕ) : ℤ)+(c.dp : ℤ)

instance (D : ℕ) (c : Witness) (i : ℕ) : Decidable (ModeConditions D c i) := by
  unfold ModeConditions
  infer_instance

def scalarCheck (M D : ℕ) (c : Witness) : Bool :=
  decide (CoreConditions M c) &&
    (List.range 33).all (fun i => decide (ModeConditions D c i))

theorem core_of_scalar (M D : ℕ) (c : Witness)
    (h : scalarCheck M D c = true) : CoreConditions M c :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem mode_of_scalar (M D : ℕ) (c : Witness)
    (h : scalarCheck M D c = true) (i : ℕ) (hi : i < 33) :
    ModeConditions D c i :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i
    (List.mem_range.mpr hi))

def Adjacent (M : ℕ) (a b : Witness) : Prop :=
  b.n < a.n ∧
  8*(a.mid-b.mid).natAbs*b.n+4*(M+1)*(a.n-b.n) ≤ (a.h8+b.h8)*b.n

instance (M : ℕ) (a b : Witness) : Decidable (Adjacent M a b) := by
  unfold Adjacent
  infer_instance

def overlapCheck (M : ℕ) : List Witness → Bool
  | [] => true
  | [_] => true
  | a::b::xs => decide (Adjacent M a b) && overlapCheck M (b::xs)

def lastWitness (a : Witness) : List Witness → Witness
  | [] => a
  | b::xs => lastWitness b xs

def coarseMean (M n : ℕ) : ℚ :=
  (List.range 9).foldl (fun sum i =>
    let w : ℕ := 2^i
    let z : ℚ := ((n : ℚ)/4096)^w
    sum + ((2*(M/w)*w : ℕ) : ℚ)*z/(1+z)) 0

def Initial (D : ℕ) (a : Witness) : Prop :=
  a.n = 4096 ∧ 8*(((D/2 : ℕ) : ℤ)-a.mid).natAbs+8 ≤ a.h8

instance (D : ℕ) (a : Witness) : Decidable (Initial D a) := by
  unfold Initial
  infer_instance

def Final (M : ℕ) (a : Witness) : Prop :=
  a.n*M^32 ≤ 4096*(M-4)^32 ∧
  (a.mid : ℚ)-(a.h8 : ℚ)/8 ≤ coarseMean M a.n-5*((M : ℚ)+1)/128

instance (M : ℕ) (a : Witness) : Decidable (Final M a) := by
  unfold Final
  infer_instance

def rowCheck (M : ℕ) (xs : List Witness) : Bool :=
  match xs with
  | [] => false
  | a::rest =>
    let D := degree9 M
    decide (256 ≤ M ∧ M ≤ 511 ∧ D = 2*BinaryResearch.center (2*M)) &&
    decide (Initial D a) &&
    (xs.all (scalarCheck M D)) &&
    overlapCheck M xs &&
    decide (Final M (lastWitness a rest))

/-- The rounded array can be identically zero in the tails without losing
the exact polynomial envelope: checking the first omitted zero triple on
each side suffices, since the quadratic bound decreases with distance. -/
theorem zero_tail_window (r : ℤ → ℤ) (L U xi B R2 E : ℤ)
    (hL : L ≤ xi) (hU : xi ≤ U) (hB : 0 ≤ B)
    (hz : ∀ j, j < L ∨ U < j → r j = 0)
    (hw : ∀ j, L-2 ≤ j → j ≤ U+2 →
      B*(R2-(j-xi)^2) ≤ 2*r j-r (j-1)-r (j+1)-E)
    (j : ℤ) : B*(R2-(j-xi)^2) ≤ 2*r j-r (j-1)-r (j+1)-E := by
  by_cases hj : L-2 ≤ j ∧ j ≤ U+2
  · exact hw j hj.1 hj.2
  · have hside : j < L-2 ∨ U+2 < j := by omega
    rcases hside with h | h
    · have h0 := hw (L-2) (by omega) (by omega)
      rw [hz (L-2) (by omega), hz (L-2-1) (by omega),
        hz (L-2+1) (by omega)] at h0
      rw [hz j (by omega), hz (j-1) (by omega), hz (j+1) (by omega)]
      have hp := mul_nonneg (show 0 ≤ L-2-j by omega)
        (show 0 ≤ 2*xi-j-(L-2) by omega)
      have hs : (L-2-xi)^2 ≤ (j-xi)^2 := by nlinarith only [hp]
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left hs R2) hB
      exact hm.trans h0
    · have h0 := hw (U+2) (by omega) (by omega)
      rw [hz (U+2) (by omega), hz (U+2-1) (by omega),
        hz (U+2+1) (by omega)] at h0
      rw [hz j (by omega), hz (j-1) (by omega), hz (j+1) (by omega)]
      have hp := mul_nonneg (show 0 ≤ j-(U+2) by omega)
        (show 0 ≤ j+(U+2)-2*xi by omega)
      have hs : (U+2-xi)^2 ≤ (j-xi)^2 := by nlinarith only [hp]
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left hs R2) hB
      exact hm.trans h0

end Swarm.BBFM7.CentralWitnessData
