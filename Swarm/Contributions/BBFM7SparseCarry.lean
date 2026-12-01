import Swarm.Contributions.BBFM7CommonScaleCarry
import Swarm.Contributions.BBFM7CentralPackedEnvelope

/-!
# Directed sparse carry arithmetic

The 64-bit coefficient scale is independent of the audited 161-bit
radix. Upper masses are checked at every operation. A product with a
three-term factor uses only three scalar multiplications and two shifts.
The old #375 signed offset guard is used literally, with the actual
outward mass rather than an assumed probability normalization.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open scoped BigOperators

namespace Swarm.BBFM7.SparseCarry
open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits hiding scale Lower
open Swarm.BBFM7.CentralPackedGuard

def S : ℕ := 2^64

def sh (x w : ℕ) : ℕ := x <<< (161*w)

lemma sh_eq (x w : ℕ) : sh x w = x*(2^161)^w := by
  rw [sh, Nat.shiftLeft_eq, pow_mul]

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

lemma ceilDiv_ge (a b : ℕ) (hb : 0 < b) :
    a ≤ ceilDiv a b*b := by
  have h := Nat.mod_add_div (a+b-1) b
  have hlt := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm b] at h
  unfold ceilDiv
  omega

lemma ceilDiv_cast (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/(b:ℝ) ≤ (ceilDiv a b:ℝ) := by
  have h : (a:ℝ) ≤ (ceilDiv a b:ℝ)*(b:ℝ) := by
    exact_mod_cast ceilDiv_ge a b hb
  exact (div_le_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).2 h

lemma floor_ratio (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/(b:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))).2
  exact_mod_cast Nat.div_mul_le_self a b

structure Factor where
  a : ℕ
  c : ℕ
  e : ℕ
  up : ℕ
  stride : ℕ

def Factor.packed (f : Factor) : ℕ := f.a+sh f.c f.stride+sh f.e (2*f.stride)

def Factor.raw (f : Factor) (x : ℕ) : ℕ :=
  f.a*x+sh (f.c*x) f.stride+sh (f.e*x) (2*f.stride)

theorem Factor.raw_eq (f : Factor) (x : ℕ) :
    f.raw x = x*f.packed := by
  simp only [Factor.raw, Factor.packed, sh_eq]
  ring

structure State where
  p : ℕ
  u : ℕ
  ok : Bool

def initial : State := ⟨S,S,true⟩

def State.apply (D : ℕ) (s : State) (f : Factor) : State :=
  let u := ceilDiv (s.u*f.up) S
  ⟨floorPacked 161 64 (D+1) (f.raw s.p), u,
    s.ok && decide (s.u*f.up < radix ∧ u ≤ CentralPackedDigits.scale)⟩

def State.add (s t : State) : State :=
  ⟨s.p+t.p, s.u+t.u, s.ok && t.ok &&
    decide (s.u+t.u ≤ CentralPackedDigits.scale)⟩

noncomputable section

/-- Both the lower coefficients and upper mass refer to the SAME
polynomial, in units S, not to a supplied probability table. -/
def State.Rep (s : State) (P : ℝ[X]) : Prop :=
  (∀ k, (digit 161 s.p k : ℝ) ≤ (S:ℝ)*P.coeff k) ∧
    (S:ℝ)*P.eval 1 ≤ (s.u:ℝ)

lemma State.Rep.nonneg {s : State} {P : ℝ[X]} (h : s.Rep P) (k : ℕ) :
    0 ≤ P.coeff k := by
  have hd := h.1 k
  have hh : 0 ≤ (digit 161 s.p k:ℝ) := by positivity
  exact nonneg_of_mul_nonneg_right (hh.trans hd) (by norm_num [S])

lemma State.Rep.mass_le {s : State} {P : ℝ[X]} (h : s.Rep P) :
    (decode 161 s.p).eval 1 ≤ (s.u:ℤ) := by
  have hm := real_eval_one_mono (decodeReal 161 s.p) (C (S:ℝ)*P)
    (fun k => by rw [decodeReal_coeff _ _ _ (by decide), coeff_C_mul]; exact h.1 k)
  rw [decodeReal_eval_one, eval_mul, eval_C] at hm
  exact_mod_cast hm.trans h.2

theorem initial_rep : initial.Rep (1:ℝ[X]) := by
  constructor
  · intro k
    have hd := decode_eq_of_eval 161 S (by decide) (C (S:ℤ))
      (fun i => by simp; split <;> positivity)
      (fun i => by simp; split <;> norm_num [S])
      (by simp)
    have hc := congrArg (fun P : ℤ[X] => P.coeff k) hd
    rw [decode_coeff _ _ _ (by decide)] at hc
    cases k with
    | zero =>
      simp [initial] at ⊢
      simp at hc
      exact_mod_cast hc.le
    | succ k =>
      have hC : C (1 : ℝ) = (1 : ℝ[X]) := map_one C
      have hcoeff : (1 : ℝ[X]).coeff (k+1) = 0 := calc
        _ = (C (1 : ℝ)).coeff (k+1) :=
          congrArg (fun P : ℝ[X] => P.coeff (k+1)) hC.symm
        _ = 0 := by rw [coeff_C, ite_eq_right (Nat.succ_ne_zero k)]
      simp at hc
      change (digit 161 S (k+1):ℝ) ≤ (S:ℝ)*(1:ℝ[X]).coeff (k+1)
      rw [hcoeff, mul_zero]
      exact_mod_cast hc.le
  · simp [initial]

/-- Generalized carry-free product: unlike the original #375 lower_mul,
the operands may have mass greater than one. The executable upper bounds
pay for the raw digit width. -/
theorem State.apply_rep (D : ℕ) (s : State) (f : Factor) (P Q : ℝ[X])
    (hs : s.Rep P) (hf : (State.mk f.packed f.up true).Rep Q)
    (hc : (s.apply D f).ok = true) :
    (s.apply D f).Rep (P*Q) := by
  have hfit : s.u*f.up < radix := by
    have hh := Bool.and_eq_true_iff.mp hc
    exact (of_decide_eq_true hh.2 : s.u*f.up < radix ∧
      ceilDiv (s.u*f.up) S ≤ CentralPackedDigits.scale).1
  have hm : (decode 161 s.p).eval 1 * (decode 161 f.packed).eval 1 <
      ((2^161:ℕ):ℤ) := by
    have h0 := eval_one_nonneg (decode 161 f.packed) (fun k => decode_nonneg _ _ k (by decide))
    have h1 := mul_le_mul hs.mass_le hf.mass_le h0 (by positivity : (0:ℤ) ≤ s.u)
    have h2 : ((s.u*f.up:ℕ):ℤ) < ((2^161:ℕ):ℤ) := by
      exact_mod_cast hfit
    push_cast at h2
    exact h1.trans_lt h2
  constructor
  · intro k
    change (digit 161 (floorPacked 161 64 (D+1) (f.raw s.p)) k:ℝ) ≤
      (S:ℝ)*(P*Q).coeff k
    rw [f.raw_eq]
    have hnn : 0 ≤ (P*Q).coeff k := by
      rw [coeff_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hs.nonneg i.1) (hf.nonneg i.2))
    by_cases hk : k < D+1
    · have he := congrArg (fun R : ℤ[X] => (R.map (Int.castRingHom ℝ)).coeff k)
        (decode_mul 161 s.p f.packed (by decide) hm)
      have hcast : (digit 161 (s.p*f.packed) k:ℝ) =
          (decodeReal 161 s.p * decodeReal 161 f.packed).coeff k := by
        rw [← decodeReal_coeff _ _ _ (by decide)]
        simpa [decodeReal, Polynomial.map_mul] using he
      have hconv : (decodeReal 161 s.p*decodeReal 161 f.packed).coeff k ≤
          (S:ℝ)^2*(P*Q).coeff k := by
        rw [coeff_mul, coeff_mul, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [decodeReal_coeff _ _ _ (by decide), decodeReal_coeff _ _ _ (by decide)]
        calc
          _ ≤ ((S:ℝ)*P.coeff i.1)*((S:ℝ)*Q.coeff i.2) :=
            mul_le_mul (hs.1 i.1) (hf.1 i.2) (by positivity)
              (mul_nonneg (by positivity) (hs.nonneg i.1))
          _ = _ := by ring
      have hround : ((digit 161 (s.p*f.packed) k / 2^64:ℕ):ℝ)*(S:ℝ) ≤
          (digit 161 (s.p*f.packed) k:ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (digit 161 (s.p*f.packed) k) (2^64)
      rw [floorPacked_digit _ _ _ _ _ (by decide) (by decide) hk]
      apply (mul_le_mul_iff_of_pos_right (by norm_num [S] : 0 < (S:ℝ))).mp
      calc
        _ ≤ (digit 161 (s.p*f.packed) k:ℝ) := hround
        _ ≤ (S:ℝ)^2*(P*Q).coeff k := by rw [hcast]; exact hconv
        _ = _ := by ring
    · rw [floorPacked_out _ _ _ _ _ (by decide) (by omega)]
      simpa using (mul_nonneg (by positivity : 0 ≤ (S:ℝ)) hnn)
  · have hP : 0 ≤ P.eval 1 := by
      unfold Polynomial.eval
      exact LiteralDeficiency.mass_nonneg hs.nonneg
    have hQ : 0 ≤ Q.eval 1 := by
      unfold Polynomial.eval
      exact LiteralDeficiency.mass_nonneg hf.nonneg
    have hprod := mul_le_mul hs.2 hf.2 (mul_nonneg (by positivity) hQ) (by positivity)
    have hceil : (s.u:ℝ)*(f.up:ℝ) ≤ (ceilDiv (s.u*f.up) S:ℝ)*(S:ℝ) := by
      exact_mod_cast ceilDiv_ge (s.u*f.up) S (by norm_num [S])
    change (S:ℝ)*(P*Q).eval 1 ≤ (ceilDiv (s.u*f.up) S:ℝ)
    rw [eval_mul]
    apply (mul_le_mul_iff_of_pos_right (by norm_num [S] : 0 < (S:ℝ))).mp
    nlinarith only [hprod, hceil]

theorem State.add_rep (s t : State) (P Q : ℝ[X])
    (hs : s.Rep P) (ht : t.Rep Q) (hc : (s.add t).ok = true) :
    (s.add t).Rep (P+Q) := by
  have hu : s.u+t.u ≤ CentralPackedDigits.scale :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
  have hm : (decode 161 s.p).eval 1+(decode 161 t.p).eval 1 <
      ((2^161:ℕ):ℤ) := by
    have h1 := add_le_add hs.mass_le ht.mass_le
    have h2 : ((s.u+t.u:ℕ):ℤ) < ((2^161:ℕ):ℤ) := by
      exact_mod_cast hu.trans_lt (by norm_num [CentralPackedDigits.scale])
    push_cast at h2
    exact h1.trans_lt h2
  constructor
  · intro k
    have he := congrArg (fun R : ℤ[X] => (R.map (Int.castRingHom ℝ)).coeff k)
      (decode_add 161 s.p t.p (by decide) hm)
    have hh : (digit 161 (s.p+t.p) k:ℝ) =
        (digit 161 s.p k:ℝ)+(digit 161 t.p k:ℝ) := by
      rw [← decodeReal_coeff _ _ _ (by decide), ← decodeReal_coeff _ _ _ (by decide),
        ← decodeReal_coeff _ _ _ (by decide)]
      simpa [decodeReal, Polynomial.map_add, coeff_add] using he
    change (digit 161 (s.p+t.p) k:ℝ) ≤ (S:ℝ)*(P+Q).coeff k
    rw [hh, coeff_add, mul_add]
    exact add_le_add (hs.1 k) (ht.1 k)
  · change (S:ℝ)*(P+Q).eval 1 ≤ ((s.u+t.u:ℕ):ℝ)
    rw [eval_add, mul_add, Nat.cast_add]
    exact add_le_add hs.2 ht.2

end

/-! Exact rational factor builders. H and K share the constant and
quadratic coefficients, and only H keeps the middle coefficient. -/

def squareFactor (n q w : ℕ) (keep : Bool) : Factor :=
  let den := (n+q)^2
  ⟨S*q^2/den, if keep then S*(2*n*q)/den else 0, S*n^2/den,
    if keep then S else ceilDiv (S*(q^2+n^2)) den, w⟩

def bernFactor (n q w : ℕ) : Factor :=
  ⟨S*q/(n+q), S*n/(n+q), 0, S, w⟩

def maskPass (D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → State → State
  | 0, _, _, _, _, _, s => s
  | d+1, r, m, n, q, w, s =>
    let t := s.apply D (squareFactor n q w (decide (r≠0)))
    if m%2=0 then t else maskPass D d (r-1) (m/2) (n*n) (q*q) (2*w) t

def jumpPass (D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → State → State
  | 0, _, _, _, _, s => s
  | d+1, m, n, q, w, s =>
    let t := s.apply D (bernFactor (n*n) (q*q) (2*w))
    if m%2=0 then t else jumpPass D d (m/2) (n*n) (q*q) (2*w) t

def nextLayers (D d m n q : ℕ) : ℕ → List State → List State
  | _, [] => []
  | r, s::ss =>
    let tail := nextLayers D d m n q (r+1) ss
    let pre := maskPass D d r m n q 1 s
    (if ShiftStream.carry r m then pre.add (tail.headD initial) else pre)::tail

def rows (D d M n q : ℕ) : Array State :=
  ((List.range M).foldl (fun (st : List State × Array State) m =>
    let next := nextLayers D d m n q 0 st.1
    (next,st.2.push (next.headD initial)))
    (List.replicate (d+1) initial, #[initial])).2

def prefixPass (D d M a n q : ℕ) (s : State) : State :=
  (List.range (M-a)).foldl (fun t i => jumpPass D d (a+i) n q 1 t) s

def degree9 (M : ℕ) : ℕ :=
  (List.range 9).foldl (fun s i => s+2*(M/2^i)*2^i) 0

/-- The unchanged audited #375 guard, with #373's signed mass payment.
The exterior bounds are explicit, and the scale80 cap is checked. -/
def boundedGuard (D xi R B : ℕ) (s : State) : Bool :=
  let L := s.p%(radix-1)
  let E := s.u-L
  let A := B*L/2^60
  s.ok && decide (D ≤ 10000 ∧ xi ≤ D ∧ R ≤ 10^9 ∧ B*R ≤ 2^60 ∧
    R ≤ (xi+1)^2 ∧ R ≤ (D+1-xi)^2 ∧ L ≤ s.u ∧
    s.u ≤ CentralPackedDigits.scale ∧ A ≤ CentralPackedDigits.scale ∧
    2*E+R ≤ CentralPackedDigits.scale) &&
    CentralPackedGuard.guardCheck s.p D xi R A (2*E+R)

def prefixChecks (M n R B : ℕ) (modes : List ℕ) : Bool :=
  let D := degree9 M
  let table := rows D 9 M n 4096
  (List.range 33).all (fun i =>
    let a := M-i
    let p := prefixPass D 9 M a n 4096 (table[a]?.getD initial)
    boundedGuard D (modes.getD (32-i) 0) R B p)

#print axioms Factor.raw_eq
#print axioms State.apply_rep
#print axioms State.add_rep

end Swarm.BBFM7.SparseCarry
