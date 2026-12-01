import Swarm.Contributions.BBFM7CentralReferenceReplay
import Mathlib.Tactic

/-!
# Frame-lifted central source recurrence

For a fixed tilt and level, carry the parent's increasing binomial factor
inside the child table. The large binomial-by-child product no longer has
to be computed at each row. The odd-row factor is retained exactly.

The real recurrence below is about the literal source, not a polynomial
supplied by an external certificate. The executable packed table is a
candidate for a separate directed digit soundness and kernel replay.
-/

open Polynomial BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CentralReferenceReplay
open Swarm.BBFM7.LiteralDeficiency

namespace Swarm.BBFM7.CentralLiftedFrames

set_option maxHeartbeats 1000000

noncomputable section

/-- A frame is applied once per local row increment. Its power absorbs all
previous levels' binomial factors. -/
def frameRow (F : ℝ[X]) (w m : ℕ) (z : ℝ) : ℝ[X] :=
  F^m * (scaledRow m z).comp (X^w)

def frameNext (F : ℝ[X]) (w : ℕ) (z : ℝ) : ℝ[X] :=
  F * ((normBern z).comp (X^w))^2

lemma scaledRow_zero (z : ℝ) : scaledRow 0 z = 1 := by
  simp [scaledRow, refMass, tailFactor_self, numB_zero, tiltedPoly,
    SourcePathKernel.mass]

theorem frameRow_zero (F : ℝ[X]) (w : ℕ) (z : ℝ) :
    frameRow F w 0 z = 1 := by
  simp [frameRow, scaledRow_zero]

theorem frameRow_root (m : ℕ) (z : ℝ) :
    frameRow 1 1 m z = scaledRow m z := by
  simp [frameRow]

/-- Exact all-depth, both-parity recurrence on the actual scaled numerator.
The left multiplier depends only on the jump length and the current frame.
For an even row the child is copied, without a convolution; for an odd row
it is multiplied by one fixed frame. -/
theorem frameRow_step (F : ℝ[X]) (w m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    frameRow F w (m+1) z =
      C (alpha z) * (F * (normPoly (jump m) z).comp (X^w)) *
        frameRow F w m z +
      C (beta (m+1) z) * (frameNext F w z)^((m+1)%2) *
        frameRow ((frameNext F w z)^2) (w*2) ((m+1)/2) (z^2) := by
  have hc (P : ℝ[X]) :
      (P.comp (X^2)).comp (X^w) = P.comp (X^(w*2)) := by
    rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  have hbin : F^(m+1) * ((normBern z).comp (X^w))^(2*(m+1)) =
      (frameNext F w z)^(m+1) := by
    unfold frameNext
    rw [mul_pow, ← pow_mul]
  have hsplit : (frameNext F w z)^(m+1) =
      (frameNext F w z)^((m+1)%2) * ((frameNext F w z)^2)^((m+1)/2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  unfold frameRow
  rw [scaledRow_step m z hz]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp]
  rw [hc, mul_add]
  congr 1
  · rw [pow_succ]
    ring
  · calc
      _ = C (beta (m+1) z) *
          (F^(m+1) * ((normBern z).comp (X^w))^(2*(m+1))) *
          (scaledRow ((m+1)/2) (z^2)).comp (X^(w*2)) := by ring
      _ = _ := by rw [hbin, hsplit]; ring

/-- The new recursive specification, with no assumed source array. -/
def frameRec (m : ℕ) (F : ℝ[X]) (w : ℕ) (z : ℝ) : ℝ[X] :=
  match m with
  | 0 => 1
  | j+1 =>
    let U := frameNext F w z
    C (alpha z) * (F * (normPoly (jump j) z).comp (X^w)) *
      frameRec j F w z +
    C (beta (j+1) z) * U^((j+1)%2) *
      frameRec ((j+1)/2) (U^2) (w*2) (z^2)
termination_by m
decreasing_by all_goals omega

theorem frameRec_eq (m : ℕ) (F : ℝ[X]) (w : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    frameRec m F w z = frameRow F w m z := by
  induction m using Nat.strong_induction_on generalizing F w z with
  | h m ih =>
    cases m with
    | zero => rw [frameRec, frameRow_zero]
    | succ j =>
      rw [frameRec, frameRow_step F w j z hz]
      dsimp only
      rw [ih j (by omega) F w z hz,
        ih ((j+1)/2) (by omega) ((frameNext F w z)^2) (w*2) (z^2) (sq_nonneg z)]

/-- At the root the recursively lifted frame is exactly the protected
source numerator at its reference-denominator scaling. -/
theorem frameRec_actual (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    frameRec m 1 1 z = scaledRow m z := by
  rw [frameRec_eq m 1 1 z hz, frameRow_root]

theorem frameNext_mass (F : ℝ[X]) (w : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hF : polyMass F = 1) : polyMass (frameNext F w z) = 1 := by
  rw [frameNext, polyMass_mul, polyMass_pow', polyMass_comp_X_pow,
    normBern_mass z hz, hF]
  norm_num

theorem frameRow_mass (F : ℝ[X]) (w m : ℕ) (z : ℝ)
    (hF : polyMass F = 1) :
    polyMass (frameRow F w m z) = polyMass (scaledRow m z) := by
  rw [frameRow, polyMass_mul, polyMass_pow', polyMass_comp_X_pow, hF,
    one_pow, one_mul]

lemma alpha_le_one (z : ℝ) (hz : 0 ≤ z) : alpha z ≤ 1 := by
  unfold alpha
  rw [← one_div]
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  nlinarith [sq_nonneg z]

lemma beta_le_one (m : ℕ) (z : ℝ) (_hz : 0 ≤ z) : beta m z ≤ 1 := by
  have hm : m%2=0 ∨ m%2=1 := by omega
  rcases hm with h | h
  · simp [beta, h]
  · unfold beta
    rw [h, pow_one, ← one_div]
    apply (div_le_iff₀ (show 0 < 1+z^2 by positivity)).2
    nlinarith [sq_nonneg z]

lemma scaledRow_mass_nonneg (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ polyMass (scaledRow m z) := by
  induction m using Nat.strong_induction_on generalizing z with
  | h m ih =>
    cases m with
    | zero => simp [scaledRow_zero, polyMass]
    | succ j =>
      rw [scaledMass_step j z hz]
      exact add_nonneg
        (mul_nonneg (alpha_nonneg z hz) (ih j (by omega) z hz))
        (mul_nonneg (beta_nonneg (j+1) z hz)
          (ih ((j+1)/2) (by omega) (z^2) (sq_nonneg z)))

/-- A simple dyadic upper mass cap; independent of the tilt and all
certificate parameters. cap(9) = 2^45. -/
def cap : ℕ → ℕ
  | 0 => 1
  | d+1 => 2^(d+1)*cap d

lemma cap_pos (d : ℕ) : 0 < cap d := by
  induction d with
  | zero => simp [cap]
  | succ d ih => exact Nat.mul_pos (Nat.two_pow_pos _) ih

/-- The uniform mass bound pays the carry width of any product of one
framed source row by a fixed subprobability polynomial. -/
theorem scaledRow_mass_cap (d m : ℕ) (hm : m < 2^d) (z : ℝ) (hz : 0 ≤ z) :
    polyMass (scaledRow m z) ≤ (cap d : ℝ) := by
  induction d generalizing m z with
  | zero =>
    have h0 : m = 0 := by simpa using hm
    subst m
    simp [scaledRow_zero, polyMass, cap]
  | succ d ih =>
    have aux (j : ℕ) (hj : j < 2^(d+1)) (y : ℝ) (hy : 0 ≤ y) :
        polyMass (scaledRow j y) ≤ ((j+1 : ℕ) : ℝ)*(cap d : ℝ) := by
      induction j with
      | zero =>
        have h1 : 1 ≤ cap d := by have := cap_pos d; omega
        simpa [scaledRow_zero, polyMass] using
          (show (1 : ℝ) ≤ (cap d : ℝ) by exact_mod_cast h1)
      | succ j hjih =>
        have hp := hjih (by omega)
        have hc : (j+1)/2 < 2^d := by rw [pow_succ] at hj; omega
        have hchild := ih ((j+1)/2) hc (y^2) (sq_nonneg y)
        have hl := mul_le_mul_of_nonneg_right (alpha_le_one y hy)
          (scaledRow_mass_nonneg j y hy)
        have hr := mul_le_mul_of_nonneg_right (beta_le_one (j+1) y hy)
          (scaledRow_mass_nonneg ((j+1)/2) (y^2) (sq_nonneg y))
        rw [scaledMass_step j y hy]
        push_cast at hp ⊢
        linarith only [hp, hchild, hl, hr]
    have h1 := aux m hm z hz
    have h2 : m+1 ≤ 2^(d+1) := by omega
    have h2R : ((m+1:ℕ):ℝ) ≤ ((2^(d+1):ℕ):ℝ) := by exact_mod_cast h2
    have hh := mul_le_mul_of_nonneg_right h2R (show 0 ≤ (cap d:ℝ) by positivity)
    exact h1.trans (by simpa only [cap, Nat.cast_mul] using hh)

theorem actual_mass_bound (m : ℕ) (hm : m ≤ 511) (z : ℝ) (hz : 0 ≤ z) :
    polyMass (scaledRow m z) ≤ (2:ℝ)^45 := by
  have h := scaledRow_mass_cap 9 m (by omega) z hz
  norm_num [cap] at h ⊢
  exact h

theorem framed_mass_bound (F : ℝ[X]) (w m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hm : m ≤ 511) (hF : polyMass F = 1) :
    polyMass (frameRow F w m z) ≤ (2:ℝ)^45 := by
  rw [frameRow_mass F w m z hF]
  exact actual_mass_bound m hm z hz

end

/-! Fixed-point packed table. This uses the unchanged #373 radix, mass
deficit guard, and the same 33 prefixes. Each frame is precomputed just
once per depth. The exact upper mass recurrence is unchanged. -/

/-- Incremental jump products. Index t is the product of t+1 normalized
binary factors, starting at stride 2*w. -/
def jumpList (D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, _ => []
  | t+1, n, q, stride, p =>
    let v := mulPack D p (bernPack n q stride)
    v :: jumpList D t (n*n) (q*q) (2*stride) v

def jumpTable (D d n q stride : ℕ) : Array ℕ :=
  (jumpList D d (n*n) (q*q) (2*stride) scale).toArray

def liftedRows (D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Array (ℕ × ℕ)
  | 0, _, _, _, _, _ => #[(scale,scale)]
  | d+1, M, n, q, stride, f =>
    if M = 0 then #[(scale,scale)] else
    let bit := bernPack n q stride
    let pair := mulPack D bit bit
    let u := mulPack D f pair
    let sub := liftedRows D d (M/2) (n*n) (q*q) (2*stride) (mulPack D u u)
    let a := scale*q*q/((n+q)^2)
    let au := ceilDiv (scale*q*q) ((n+q)^2)
    let b := scale*q*q/(n*n+q*q)
    let bu := ceilDiv (scale*q*q) (n*n+q*q)
    let odd := mulPack D u b
    let js := (jumpTable D (d+1) n q stride).map (fun j =>
      mulPack D (mulPack D f j) a)
    (List.range M).foldl (fun (st : Array (ℕ × ℕ)) i =>
      let m := i+1
      let prev := st[i]?.getD (0,0)
      let child := sub[m/2]?.getD (0,0)
      let left := js[padicValNat 2 m]?.getD 0
      let p := mulPack D prev.1 left +
        (if m%2=0 then child.1 else mulPack D child.1 odd)
      let b1 := if m%2=0 then scale else bu
      let massUpper := ceilDiv (au*prev.2) scale + ceilDiv (b1*child.2) scale
      st.push (p,massUpper)) #[(scale,scale)]

def liftedPrefixChecks (M n R B : ℕ) (modes : List ℕ) : Bool :=
  let D := degree9 M
  let table := liftedRows D 9 M n 4096 1 scale
  let js := jumpTable D 9 n 4096 1
  ((List.range 33).foldl (fun (st : ℕ × Bool) i =>
    let a := M-i
    let row := table[a]?.getD (0,0)
    let p := mulPack D row.1 st.1
    let check := guardCheck D p row.2 (modes.getD (32-i) 0) R B
    let next := mulPack D st.1 (js[padicValNat 2 a]?.getD 0)
    (next,st.2 && check)) (scale,true)).2

#print axioms frameRow_step
#print axioms frameRec_actual
#print axioms frameRow_mass
#print axioms actual_mass_bound

end Swarm.BBFM7.CentralLiftedFrames
