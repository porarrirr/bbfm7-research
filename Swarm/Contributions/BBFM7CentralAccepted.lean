import Swarm.Contributions.BBFM7CentralUnconditionalCurvature
import Mathlib.Tactic

/-!
Concrete scalar witnesses for the accepted-only central replay. The coefficient
checks are a separate obligation. The stored list contains only witnesses, not
assumed facts. All the scalar checks are closed exact computations.
-/

namespace Swarm.BBFM7.CentralAccepted

structure Witness where
  num : ℕ
  B : ℕ
  R2 : ℕ
  gamma : ℕ
  h8 : ℕ
  dm : ℕ
  dp : ℕ
  u8 : ℕ
  modes : List ℕ

def center9 (M : ℕ) : ℕ :=
  (List.range 9).foldl (fun s i => s + (M / 2^i)*2^i) 0

def mode (w : Witness) (i : ℕ) : ℕ := w.modes.getD i 0

def shift (w : Witness) : ℤ := (mode w 32 : ℤ) - (w.gamma : ℤ)

/-- Four times the improved #345 moment budget. -/
def budget4 (M : ℕ) (w : Witness) : ℕ :=
  2*(M+1)+4+4*(w.dm+w.gamma)^2+(5+(2*w.dp+1-2*w.gamma))^2

def localCheck (M : ℕ) (w : Witness) : Bool :=
  decide (1536 ≤ w.num ∧ w.num ≤ 4096 ∧ 65536 ≤ w.B ∧
    w.B ≤ 2^60 ∧ w.R2 < 10^9 ∧ 4 ≤ w.h8 ∧ w.modes.length = 33 ∧
    16*budget4 M w ≤ w.u8^2 ∧
    (w.u8+w.h8+4)^2+576 ≤ 64*w.R2) &&
  (List.range 33).all (fun i =>
    decide (mode w i ≤ 2*center9 M ∧
      mode w i ≤ mode w 32+w.dm ∧
      mode w 32 ≤ mode w i+(32-i)+w.dp))

def overlapCheck (M : ℕ) (a b : Witness) : Bool :=
  decide (0 < b.num ∧ b.num < a.num ∧
    8*(shift a-shift b).natAbs*b.num+4*(M+1)*(a.num-b.num) ≤
      (a.h8+b.h8)*b.num)

def adjacentCheck (M : ℕ) : List Witness → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => overlapCheck M a b && adjacentCheck M (b :: rest)

def coarseMeanQ (M n : ℕ) : ℚ :=
  (List.range 9).foldl (fun s i =>
    let w : ℕ := 2^i
    let p : ℚ := ((n : ℚ)/4096)^w
    s + 2*(M/w : ℕ)*(w : ℚ)*p/(1+p)) 0

def endpointCheck (M : ℕ) (w : Witness) : Bool :=
  decide (w.num*M^32 ≤ 4096*(M-4)^32 ∧
    (shift w : ℚ)-(w.h8 : ℚ)/8 ≤ coarseMeanQ M w.num-5*(M+1 : ℕ)/128)

def checkRow (M : ℕ) (ws : List Witness) : Bool :=
  match ws with
  | [] => false
  | a :: rest =>
    decide (a.num = 4096 ∧
      8*((center9 M : ℤ)-shift a).natAbs+8 ≤ a.h8) &&
    ws.all (localCheck M) && adjacentCheck M ws &&
    endpointCheck M (rest.getLastD a)

/-- A zero aligned coefficient really can be omitted when its mantissa
is smaller than the alignment divisor. -/
theorem alignment_zero (m base divisor : ℕ) (hm : m < base)
    (hd : base ≤ divisor) : m/divisor = 0 :=
  Nat.div_eq_of_lt (hm.trans_le hd)

/-- A single nearest all-zero triple pays for every farther all-zero
triple. In particular, no sign test is skipped merely because it lies
outside the polynomial's mode window. -/
theorem zeroTripleReuse (B R2 err d d0 : ℤ)
    (hB : 0 ≤ B) (hd0 : 0 ≤ d0) (hd : d0 ≤ d)
    (h0 : B*(R2-d0^2) ≤ -err) :
    B*(R2-d^2) ≤ -err := by
  have hs : d0^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d+d0 by omega)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hs R2) hB).trans h0

/-- Rational upper bounds on the square root suffice for #345's new
nine-unit radius slack. -/
theorem radius_from_upper (S U h R : ℝ) (hS : 0 ≤ S)
    (hU : 0 ≤ U) (hh : 0 ≤ h) (hs : S ≤ U^2)
    (hr : (U+h+1/2)^2 ≤ R-9) :
    (Real.sqrt S+h+1/2)^2 ≤ R-9 := by
  have hsr := Real.sqrt_nonneg S
  have hsq := Real.sq_sqrt hS
  have hsU : Real.sqrt S ≤ U := by
    by_contra! hx
    have hp := mul_pos (sub_pos.mpr hx) (show 0 < Real.sqrt S+U by linarith)
    nlinarith only [hp, hsq, hs]
  have hp := mul_nonneg (show 0 ≤ U-Real.sqrt S by linarith)
    (show 0 ≤ U+Real.sqrt S+2*h+1 by linarith)
  nlinarith only [hp, hr]

#print axioms alignment_zero
#print axioms zeroTripleReuse
#print axioms radius_from_upper

end Swarm.BBFM7.CentralAccepted
