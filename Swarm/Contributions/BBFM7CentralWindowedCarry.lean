import Swarm.Contributions.BBFM7CommonScaleCarry
import Swarm.Contributions.BBFM7CentralPackedEnvelope

/-!
# Shifted-window directed sparse carry arithmetic

Each state `(off, p, u, ok)` represents the shifted polynomial
`X^off * decode 161 p` at scale `S = 2^64` with outward upper mass `u`.
Trailing zero digits are shifted into `off` without losing mass, while
precomputing the floor mask `fmask` and the nine dyadic factor triples
eliminates redundant big-integer mask divisions and factor divisions
inside kernel replay.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.CommonScaleCarry
open scoped BigOperators

namespace Swarm.BBFM7.CentralWindowedCarry

open Swarm.BBFM7.CentralPackedReplay
open Swarm.BBFM7.CentralPackedDigits hiding scale Lower
open Swarm.BBFM7.CentralPackedGuard

def S : ℕ := 2^64

def sh (x w : ℕ) : ℕ := x <<< (161 * w)

lemma sh_eq (x w : ℕ) : sh x w = x * (2^161)^w := by
  rw [sh, Nat.shiftLeft_eq, pow_mul]

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma ceilDiv_ge (a b : ℕ) (hb : 0 < b) :
    a ≤ ceilDiv a b * b := by
  have h := Nat.mod_add_div (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm b] at h
  unfold ceilDiv
  omega

lemma ceilDiv_cast (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have h : (a : ℝ) ≤ (ceilDiv a b : ℝ) * (b : ℝ) := by
    exact_mod_cast ceilDiv_ge a b hb
  exact (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).2 h

lemma floor_ratio (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).2
  exact_mod_cast Nat.div_mul_le_self a b

def floorMask (n : ℕ) : ℕ := repeatDigits (2^161) (2^(161 - 64) - 1) n

lemma floorPacked_eq_mask (n x : ℕ) :
    (x >>> 64) &&& floorMask n = floorPacked 161 64 n x := rfl

lemma digit_shiftRight_mul (x k j : ℕ) :
    digit 161 (x >>> (161 * k)) j = digit 161 x (j + k) := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, pow_mul, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm k j]

lemma digit_shiftLeft_mul (x d j : ℕ) :
    digit 161 (sh x d) j = if j < d then 0 else digit 161 x (j - d) := by
  unfold digit
  rw [sh_eq]
  by_cases hj : j < d
  · rw [ite_eq_left hj]
    have hpow : (2^161 : ℕ)^d = (2^161)^j * (2^161)^(d - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj.le]
    have hpos : 0 < (2^161 : ℕ)^j := by positivity
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm x ((2^161)^j), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ hpos]
    have h1 : 1 ≤ d - j := by omega
    have hdiv : (2^161 : ℕ)^(d - j) = (2^161)^(d - j - 1) * 2^161 := by
      rw [← pow_succ, Nat.sub_add_cancel h1]
    rw [hdiv, ← Nat.mul_assoc, Nat.mul_mod_left]
  · rw [ite_eq_right hj]
    have hd : d ≤ j := Nat.le_of_not_lt hj
    have hpow : (2^161 : ℕ)^j = (2^161)^d * (2^161)^(j - d) := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    have hpos : 0 < (2^161 : ℕ)^d := by positivity
    rw [hpow, Nat.mul_comm x ((2^161)^d), Nat.mul_div_mul_left _ _ hpos]

lemma decode_sh (x d : ℕ) :
    decode 161 (sh x d) = decode 161 x * X^d := by
  ext k
  rw [decode_coeff 161 (sh x d) k (by decide), digit_shiftLeft_mul,
    Polynomial.coeff_mul_X_pow']
  split_ifs with h1 h2
  · omega
  · simp
  · rw [decode_coeff 161 x (k - d) (by decide)]
  · omega

structure Factor where
  a : ℕ
  c : ℕ
  e : ℕ
  up : ℕ
  stride : ℕ

def Factor.packed (f : Factor) : ℕ := f.a + sh f.c f.stride + sh f.e (2 * f.stride)

def Factor.raw (f : Factor) (x : ℕ) : ℕ :=
  if f.stride = 1 then
    x * (f.a + (f.c <<< 161) + (f.e <<< 322))
  else
    let p0 := f.a * x
    let p1 := if f.c = 0 then p0 else p0 + sh (f.c * x) f.stride
    if f.e = 0 then p1 else p1 + sh (f.e * x) (2 * f.stride)

set_option exponentiation.threshold 322 in
theorem Factor.raw_eq (f : Factor) (x : ℕ) :
    f.raw x = x * f.packed := by
  unfold Factor.raw Factor.packed
  by_cases h1 : f.stride = 1
  · rw [ite_eq_left h1, h1]
    simp only [sh, mul_one, Nat.shiftLeft_eq]
  · rw [ite_eq_right h1]
    dsimp only
    split_ifs <;> simp_all only [sh_eq, zero_mul, add_zero] <;> ring

structure WState where
  off : ℕ
  p : ℕ
  u : ℕ
  ok : Bool

def wInit : WState := ⟨0, S, S, true⟩

def trimMask64 : ℕ := 2^(161 * 64) - 1
def trimMask16 : ℕ := 2^(161 * 16) - 1
def trimMask4 : ℕ := 2^(161 * 4) - 1

def trimStep (k m : ℕ) (s : WState) : WState :=
  if s.p = 0 then s
  else if (s.p &&& m) = 0 then ⟨s.off + k, s.p >>> (161 * k), s.u, s.ok⟩
  else s

def WState.trim (s : WState) : WState :=
  trimStep 4 trimMask4 (trimStep 16 trimMask16 (trimStep 64 trimMask64 s))

def WState.mul (fmask : ℕ) (s t : WState) : WState :=
  let u := ceilDiv (s.u * t.u) S
  let p' := ((s.p * t.p) >>> 64) &&& fmask
  WState.trim ⟨s.off + t.off, p', u,
    s.ok && t.ok && decide (s.u * t.u < radix ∧ u ≤ CentralPackedDigits.scale)⟩

def WState.apply (fmask : ℕ) (s : WState) (f : Factor) : WState :=
  if f.c = 0 && f.e = 0 && f.a = S && f.up = S then s
  else
    let u := ceilDiv (s.u * f.up) S
    let p' := ((f.raw s.p) >>> 64) &&& fmask
    WState.trim ⟨s.off, p', u,
      s.ok && decide (s.u * f.up < radix ∧ u ≤ CentralPackedDigits.scale)⟩

def WState.add (s t : WState) : WState :=
  let o := min s.off t.off
  let p := sh s.p (s.off - o) + sh t.p (t.off - o)
  WState.trim ⟨o, p, s.u + t.u,
    s.ok && t.ok && decide (s.u + t.u ≤ CentralPackedDigits.scale)⟩

def squareFactor (n q w : ℕ) (keep : Bool) : Factor :=
  let den := (n + q)^2
  ⟨S * q^2 / den, if keep then S * (2 * n * q) / den else 0, S * n^2 / den,
    if keep then S else ceilDiv (S * (q^2 + n^2)) den, w⟩

def bernFactor (n q w : ℕ) : Factor :=
  ⟨S * q / (n + q), S * n / (n + q), 0, S, w⟩

noncomputable section

/-- Coefficientwise lower polynomial invariant for shifted packed state
`X^s.off * decode 161 s.p` and outward upper mass `s.u`, both at scale `S = 2^64`. -/
def WState.Rep (s : WState) (P : ℝ[X]) : Prop :=
  (∀ k, (if k < s.off then 0 else (digit 161 s.p (k - s.off) : ℝ)) ≤ (S : ℝ) * P.coeff k) ∧
    (S : ℝ) * P.eval 1 ≤ (s.u : ℝ)

lemma WState.Rep.nonneg {s : WState} {P : ℝ[X]} (h : s.Rep P) (k : ℕ) :
    0 ≤ P.coeff k := by
  have hd := h.1 k
  have hh : 0 ≤ (if k < s.off then (0 : ℝ) else (digit 161 s.p (k - s.off) : ℝ)) := by
    split_ifs <;> positivity
  exact nonneg_of_mul_nonneg_right (hh.trans hd) (by norm_num [S])

lemma WState.Rep.shifted_coeff {s : WState} {P : ℝ[X]} (h : s.Rep P) (k : ℕ) :
    (decodeReal 161 s.p * X^s.off).coeff k ≤ (S : ℝ) * P.coeff k := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs with hk
  · rw [decodeReal_coeff 161 s.p (k - s.off) (by decide)]
    have hnot : ¬ k < s.off := by omega
    simpa [hnot] using h.1 k
  · have hlt : k < s.off := by omega
    simpa [hlt] using h.1 k

lemma WState.Rep.mass_le {s : WState} {P : ℝ[X]} (h : s.Rep P) :
    (decode 161 s.p).eval 1 ≤ (s.u : ℤ) := by
  have hm := real_eval_one_mono (decodeReal 161 s.p * X^s.off) (C (S : ℝ) * P)
    (fun k => by rw [coeff_C_mul]; exact h.shifted_coeff k)
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    decodeReal_eval_one, Polynomial.eval_mul, Polynomial.eval_C] at hm
  exact_mod_cast hm.trans h.2

lemma WState.Rep.shift_down {s : WState} {P : ℝ[X]} (h : s.Rep P) (k : ℕ) :
    (WState.mk (s.off + k) (s.p >>> (161 * k)) s.u s.ok).Rep P := by
  refine ⟨?_, h.2⟩
  intro m
  by_cases hm : m < s.off + k
  · rw [ite_eq_left hm]
    exact mul_nonneg (by positivity) (h.nonneg m)
  · rw [ite_eq_right hm, digit_shiftRight_mul]
    have hnot : ¬ m < s.off := by omega
    have hidx : m - (s.off + k) + k = m - s.off := by omega
    rw [hidx]
    simpa [hnot] using h.1 m

lemma trimStep_ok (k m : ℕ) (s : WState) :
    (trimStep k m s).ok = s.ok := by
  unfold trimStep
  split_ifs <;> rfl

lemma WState.trim_ok (s : WState) : s.trim.ok = s.ok := by
  unfold WState.trim
  rw [trimStep_ok, trimStep_ok, trimStep_ok]

lemma trimStep_rep (k m : ℕ) {s : WState} {P : ℝ[X]} (h : s.Rep P) :
    (trimStep k m s).Rep P := by
  unfold trimStep
  split_ifs
  · exact h
  · exact h.shift_down k
  · exact h

theorem WState.trim_rep {s : WState} {P : ℝ[X]} (h : s.Rep P) :
    s.trim.Rep P :=
  trimStep_rep 4 trimMask4 (trimStep_rep 16 trimMask16 (trimStep_rep 64 trimMask64 h))

theorem wInit_rep : wInit.Rep (1 : ℝ[X]) := by
  constructor
  · intro k
    have hd := decode_eq_of_eval 161 S (by decide) (C (S : ℤ))
      (fun i => by rw [coeff_C]; split <;> positivity)
      (fun i => by rw [coeff_C]; split <;> norm_num [S])
      (by simp)
    have hc := congrArg (fun P : ℤ[X] => P.coeff k) hd
    rw [decode_coeff 161 S k (by decide)] at hc
    cases k with
    | zero =>
      simp only [wInit, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Polynomial.coeff_one,
        mul_one]
      simp at hc
      exact_mod_cast hc.le
    | succ k =>
      rw [coeff_C] at hc
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
      simp only [wInit, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Polynomial.coeff_one,
        Nat.succ_ne_zero, mul_zero]
      exact_mod_cast hc.le
  · simp [wInit]

lemma mul_untrimmed_rep (Wmax : ℕ) (s t : WState) (P Q : ℝ[X])
    (hs : s.Rep P) (ht : t.Rep Q)
    (hfit : s.u * t.u < radix) :
    (WState.mk (s.off + t.off) (((s.p * t.p) >>> 64) &&& floorMask Wmax)
      (ceilDiv (s.u * t.u) S) true).Rep (P * Q) := by
  have hm : (decode 161 s.p).eval 1 * (decode 161 t.p).eval 1 < ((2^161 : ℕ) : ℤ) := by
    have hsn := eval_one_nonneg (decode 161 s.p) (fun k => decode_nonneg 161 s.p k (by decide))
    have htn := eval_one_nonneg (decode 161 t.p) (fun k => decode_nonneg 161 t.p k (by decide))
    have hle := mul_le_mul hs.mass_le ht.mass_le htn (by positivity : (0 : ℤ) ≤ (s.u : ℤ))
    have hfitZ : ((s.u : ℤ) * (t.u : ℤ)) < ((2^161 : ℕ) : ℤ) := by
      exact_mod_cast hfit
    exact hle.trans_lt hfitZ
  have hPQnn (k : ℕ) : 0 ≤ (P * Q).coeff k := by
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hs.nonneg i.1) (ht.nonneg i.2))
  constructor
  · intro k
    by_cases hlt : k < s.off + t.off
    · rw [ite_eq_left hlt]
      exact mul_nonneg (by positivity) (hPQnn k)
    · rw [ite_eq_right hlt, floorPacked_eq_mask]
      let j := k - (s.off + t.off)
      by_cases hj : j < Wmax
      · rw [floorPacked_digit 161 64 Wmax (s.p * t.p) j (by decide) (by decide) hj]
        have hcast : (digit 161 (s.p * t.p) j : ℝ) =
            (decodeReal 161 s.p * decodeReal 161 t.p).coeff j := by
          have he := congrArg (fun R : ℤ[X] => (R.map (Int.castRingHom ℝ)).coeff j)
            (decode_mul 161 s.p t.p (by decide) hm)
          have he' : (Polynomial.map (Int.castRingHom ℝ) (decode 161 (s.p * t.p))).coeff j =
              (decodeReal 161 s.p * decodeReal 161 t.p).coeff j := by
            simpa [decodeReal, Polynomial.map_mul] using he
          exact (decodeReal_coeff 161 (s.p * t.p) j (by decide)).symm.trans he'
        have hshift_eq : (decodeReal 161 s.p * decodeReal 161 t.p).coeff j =
            ((decodeReal 161 s.p * X^s.off) * (decodeReal 161 t.p * X^t.off)).coeff k := by
          have hpoly : (decodeReal 161 s.p * X^s.off) * (decodeReal 161 t.p * X^t.off) =
              (decodeReal 161 s.p * decodeReal 161 t.p) * X^(s.off + t.off) := by
            rw [pow_add]
            ring
          rw [hpoly, Polynomial.coeff_mul_X_pow', ite_eq_left (by omega : s.off + t.off ≤ k)]
        have hconv : (decodeReal 161 s.p * decodeReal 161 t.p).coeff j ≤
            (S : ℝ)^2 * (P * Q).coeff k := by
          rw [hshift_eq, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          have h1 := hs.shifted_coeff i.1
          have h2 := ht.shifted_coeff i.2
          have h1nn : 0 ≤ (decodeReal 161 s.p * X^s.off).coeff i.1 := by
            rw [Polynomial.coeff_mul_X_pow']
            split_ifs
            · rw [decodeReal_coeff 161 s.p _ (by decide)]; positivity
            · rfl
          have h2nn : 0 ≤ (decodeReal 161 t.p * X^t.off).coeff i.2 := by
            rw [Polynomial.coeff_mul_X_pow']
            split_ifs
            · rw [decodeReal_coeff 161 t.p _ (by decide)]; positivity
            · rfl
          have hPnn : 0 ≤ (S : ℝ) * P.coeff i.1 := mul_nonneg (by positivity) (hs.nonneg i.1)
          have hQnn : 0 ≤ (S : ℝ) * Q.coeff i.2 := mul_nonneg (by positivity) (ht.nonneg i.2)
          calc
            _ ≤ ((S : ℝ) * P.coeff i.1) * ((S : ℝ) * Q.coeff i.2) :=
              mul_le_mul h1 h2 h2nn hPnn
            _ = (S : ℝ)^2 * (P.coeff i.1 * Q.coeff i.2) := by ring
        have hfl := floor_ratio (digit 161 (s.p * t.p) j) S (by norm_num [S])
        have hSpos : 0 < (S : ℝ) := by norm_num [S]
        have hdiv : (digit 161 (s.p * t.p) j : ℝ) / (S : ℝ) ≤ (S : ℝ) * (P * Q).coeff k := by
          rw [hcast]
          apply (div_le_iff₀ hSpos).2
          simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using hconv
        exact hfl.trans hdiv
      · rw [floorPacked_out 161 64 Wmax (s.p * t.p) j (by decide) (by omega), Nat.cast_zero]
        exact mul_nonneg (by positivity) (hPQnn k)
  · have hPnn : 0 ≤ P.eval 1 := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      exact Finset.sum_nonneg (fun i _ => by simp only [one_pow, mul_one]; exact hs.nonneg i)
    have hQnn : 0 ≤ Q.eval 1 := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      exact Finset.sum_nonneg (fun i _ => by simp only [one_pow, mul_one]; exact ht.nonneg i)
    have hprod : ((S : ℝ) * P.eval 1) * ((S : ℝ) * Q.eval 1) ≤ (s.u : ℝ) * (t.u : ℝ) :=
      mul_le_mul hs.2 ht.2 (mul_nonneg (by positivity) hQnn) (by positivity)
    have hceil := ceilDiv_cast (s.u * t.u) S (by norm_num [S])
    have hSpos : 0 < (S : ℝ) := by norm_num [S]
    rw [Polynomial.eval_mul]
    have h1 : (S : ℝ) * (P.eval 1 * Q.eval 1) ≤ ((s.u * t.u : ℕ) : ℝ) / (S : ℝ) := by
      apply (le_div_iff₀ hSpos).2
      push_cast
      nlinarith only [hprod]
    exact h1.trans hceil

theorem WState.mul_ok (fmask : ℕ) (s t : WState)
    (h : (s.mul fmask t).ok = true) : s.ok = true ∧ t.ok = true := by
  unfold WState.mul at h
  rw [WState.trim_ok] at h
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem WState.mul_rep (Wmax : ℕ) (s t : WState) (P Q : ℝ[X])
    (hs : s.Rep P) (ht : t.Rep Q)
    (hc : (s.mul (floorMask Wmax) t).ok = true) :
    (s.mul (floorMask Wmax) t).Rep (P * Q) := by
  have hfit : s.u * t.u < radix := by
    unfold WState.mul at hc
    rw [WState.trim_ok] at hc
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2 :
      s.u * t.u < radix ∧ ceilDiv (s.u * t.u) S ≤ CentralPackedDigits.scale).1
  unfold WState.mul
  exact WState.trim_rep (mul_untrimmed_rep Wmax s t P Q hs ht hfit)

theorem WState.apply_ok (fmask : ℕ) (s : WState) (f : Factor)
    (h : (s.apply fmask f).ok = true) : s.ok = true := by
  unfold WState.apply at h
  split_ifs at h
  · exact h
  · rw [WState.trim_ok] at h
    exact (Bool.and_eq_true_iff.mp h).1

theorem WState.apply_rep (Wmax : ℕ) (s : WState) (f : Factor) (P Q : ℝ[X])
    (hs : s.Rep P) (hf : (WState.mk 0 f.packed f.up true).Rep Q)
    (hc : (s.apply (floorMask Wmax) f).ok = true) :
    (s.apply (floorMask Wmax) f).Rep (P * Q) := by
  unfold WState.apply at hc ⊢
  by_cases hnoop : (f.c = 0 && f.e = 0 && f.a = S && f.up = S) = true
  · rw [ite_eq_left hnoop]
    -- When c=0, e=0, a=S, up=S, f.packed = S and Q must equal 1!
    have h1 := Bool.and_eq_true_iff.mp hnoop
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have h3 := Bool.and_eq_true_iff.mp h2.1
    have hfc : f.c = 0 := of_decide_eq_true h3.1
    have hfe : f.e = 0 := of_decide_eq_true h3.2
    have hfa : f.a = S := of_decide_eq_true h2.2
    have hfu : f.up = S := of_decide_eq_true h1.2
    have hpack : f.packed = S := by
      simp [Factor.packed, hfc, hfe, hfa, sh]
    have hQ0 : (1 : ℝ) ≤ Q.coeff 0 := by
      have h0 := hf.1 0
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hpack] at h0
      have hd0 : digit 161 S 0 = S := by
        unfold digit
        simp only [pow_zero, Nat.div_one]
        exact Nat.mod_eq_of_lt (by norm_num [S])
      rw [hd0] at h0
      have hSpos : 0 < (S : ℝ) := by norm_num [S]
      nlinarith only [h0, hSpos]
    have hQsum : Q.eval 1 ≤ 1 := by
      have h2 := hf.2
      rw [hfu] at h2
      have hSpos : 0 < (S : ℝ) := by norm_num [S]
      nlinarith only [h2, hSpos]
    have hQeq : Q = 1 := by
      have hsupp : ∀ k ≠ 0, Q.coeff k = 0 := by
        intro k hk
        by_contra hne
        have hpos : 0 < Q.coeff k := lt_of_le_of_ne (hf.nonneg k) (Ne.symm hne)
        have hmem0 : (0 : ℕ) ∈ Q.support ∪ {0, k} := by simp
        have hmemk : k ∈ Q.support ∪ {0, k} := by simp
        have hev := real_eval_one_on Q (Q.support ∪ {0, k}) Finset.subset_union_left
        have hpair : ({0, k} : Finset ℕ) ⊆ Q.support ∪ {0, k} := Finset.subset_union_right
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun i _ _ => hf.nonneg i)
        rw [Finset.sum_pair (Ne.symm hk)] at hle
        linarith
      ext k
      cases k with
      | zero =>
        have hev := real_eval_one_on Q {0} (by
          intro i hi
          by_contra h0
          exact (Polynomial.mem_support_iff.mp hi) (hsupp i (by simpa using h0)))
        simp only [Finset.sum_singleton] at hev
        simp only [Polynomial.coeff_one, ↓reduceIte]
        linarith
      | succ k =>
        simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
        exact hsupp (k + 1) (Nat.succ_ne_zero k)
    rw [hQeq, mul_one]
    exact hs
  · rw [ite_eq_right hnoop] at hc ⊢
    rw [WState.trim_ok] at hc
    have hfit : s.u * f.up < radix :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2 :
        s.u * f.up < radix ∧ ceilDiv (s.u * f.up) S ≤ CentralPackedDigits.scale).1
    have hr := mul_untrimmed_rep Wmax s ⟨0, f.packed, f.up, true⟩ P Q hs hf hfit
    rw [Nat.add_zero] at hr
    rw [Factor.raw_eq]
    exact WState.trim_rep hr

theorem WState.add_ok (s t : WState)
    (h : (s.add t).ok = true) : s.ok = true ∧ t.ok = true := by
  unfold WState.add at h
  rw [WState.trim_ok] at h
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem WState.add_rep (s t : WState) (P Q : ℝ[X])
    (hs : s.Rep P) (ht : t.Rep Q) (hc : (s.add t).ok = true) :
    (s.add t).Rep (P + Q) := by
  unfold WState.add at hc ⊢
  rw [WState.trim_ok] at hc
  have hu : s.u + t.u ≤ CentralPackedDigits.scale :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
  let o := min s.off t.off
  have hs_eval : (decode 161 (sh s.p (s.off - o))).eval 1 = (decode 161 s.p).eval 1 := by
    rw [decode_sh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  have ht_eval : (decode 161 (sh t.p (t.off - o))).eval 1 = (decode 161 t.p).eval 1 := by
    rw [decode_sh, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  have hm : (decode 161 (sh s.p (s.off - o))).eval 1 +
      (decode 161 (sh t.p (t.off - o))).eval 1 < ((2^161 : ℕ) : ℤ) := by
    rw [hs_eval, ht_eval]
    have h1 := add_le_add hs.mass_le ht.mass_le
    have h2 : ((s.u + t.u : ℕ) : ℤ) < ((2^161 : ℕ) : ℤ) := by
      exact_mod_cast hu.trans_lt (by norm_num [CentralPackedDigits.scale])
    push_cast at h2
    exact h1.trans_lt h2
  apply WState.trim_rep
  constructor
  · intro k
    by_cases hlt : k < o
    · rw [ite_eq_left hlt, Polynomial.coeff_add, mul_add]
      exact add_nonneg (mul_nonneg (by positivity) (hs.nonneg k))
        (mul_nonneg (by positivity) (ht.nonneg k))
    · rw [ite_eq_right hlt]
      have hdec := congrArg (fun R : ℤ[X] => (R.map (Int.castRingHom ℝ)).coeff (k - o))
        (decode_add 161 (sh s.p (s.off - o)) (sh t.p (t.off - o)) (by decide) hm)
      have hdig : (digit 161 (sh s.p (s.off - o) + sh t.p (t.off - o)) (k - o) : ℝ) =
          (digit 161 (sh s.p (s.off - o)) (k - o) : ℝ) +
          (digit 161 (sh t.p (t.off - o)) (k - o) : ℝ) := by
        rw [← decodeReal_coeff 161 _ (k - o) (by decide),
          ← decodeReal_coeff 161 _ (k - o) (by decide),
          ← decodeReal_coeff 161 _ (k - o) (by decide)]
        simpa [decodeReal, Polynomial.map_add, Polynomial.coeff_add] using hdec
      rw [hdig, digit_shiftLeft_mul, digit_shiftLeft_mul, Polynomial.coeff_add, mul_add]
      have h1 : (if k - o < s.off - o then (0 : ℝ)
          else (digit 161 s.p (k - o - (s.off - o)) : ℝ)) ≤ (S : ℝ) * P.coeff k := by
        have ho : o ≤ s.off := min_le_left _ _
        by_cases hks : k < s.off
        · have : k - o < s.off - o := by omega
          rw [ite_eq_left this]
          simpa [hks] using hs.1 k
        · have : ¬ k - o < s.off - o := by omega
          have hsub : k - o - (s.off - o) = k - s.off := by omega
          rw [ite_eq_right this, hsub]
          simpa [hks] using hs.1 k
      have h2 : (if k - o < t.off - o then (0 : ℝ)
          else (digit 161 t.p (k - o - (t.off - o)) : ℝ)) ≤ (S : ℝ) * Q.coeff k := by
        have ho : o ≤ t.off := min_le_right _ _
        by_cases hkt : k < t.off
        · have : k - o < t.off - o := by omega
          rw [ite_eq_left this]
          simpa [hkt] using ht.1 k
        · have : ¬ k - o < t.off - o := by omega
          have hsub : k - o - (t.off - o) = k - t.off := by omega
          rw [ite_eq_right this, hsub]
          simpa [hkt] using ht.1 k
      push_cast
      have h1' : ((if k - o < s.off - o then (0 : ℕ) else digit 161 s.p (k - o - (s.off - o))) : ℝ) ≤
          (S : ℝ) * P.coeff k := by split_ifs at h1 ⊢ <;> simpa using h1
      have h2' : ((if k - o < t.off - o then (0 : ℕ) else digit 161 t.p (k - o - (t.off - o))) : ℝ) ≤
          (S : ℝ) * Q.coeff k := by split_ifs at h2 ⊢ <;> simpa using h2
      exact add_le_add h1' h2'
  · rw [Polynomial.eval_add, mul_add, Nat.cast_add]
    exact add_le_add hs.2 ht.2

def tri (a c e : ℝ) (w : ℕ) : ℝ[X] := C a + C c * X^w + C e * X^(2 * w)

theorem factor_rep (f : Factor) (a c e : ℝ)
    (ha : (f.a : ℝ) ≤ (S : ℝ) * a) (hc : (f.c : ℝ) ≤ (S : ℝ) * c)
    (he : (f.e : ℝ) ≤ (S : ℝ) * e) (ht : a + c + e ≤ 1)
    (hu : (S : ℝ) * (a + c + e) ≤ (f.up : ℝ)) :
    (WState.mk 0 f.packed f.up true).Rep (tri a c e f.stride) := by
  let Q : ℤ[X] := C (f.a : ℤ) + C (f.c : ℤ) * X^f.stride + C (f.e : ℤ) * X^(2 * f.stride)
  have hQ (k : ℕ) : 0 ≤ Q.coeff k := by
    simp only [Q, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
    split_ifs <;> positivity
  have htot : f.a + f.c + f.e ≤ S := by
    have h1 : (f.a : ℝ) + (f.c : ℝ) + (f.e : ℝ) ≤ (S : ℝ) * (a + c + e) := by
      linarith only [ha, hc, he]
    have h2 := h1.trans (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (S : ℝ)))
    have hh : (f.a : ℝ) + (f.c : ℝ) + (f.e : ℝ) ≤ (S : ℝ) := by simpa using h2
    exact_mod_cast hh
  have hmass : Q.eval 1 = (f.a : ℤ) + (f.c : ℤ) + (f.e : ℤ) := by simp [Q]
  have hbd (k : ℕ) : Q.coeff k < ((2^161 : ℕ) : ℤ) := by
    apply (coeff_le_eval_one Q hQ k).trans_lt
    rw [hmass]
    exact_mod_cast htot.trans_lt (by norm_num [S] : S < 2^161)
  have hval : Q.eval ((2^161 : ℕ) : ℤ) = (f.packed : ℤ) := by
    simp [Q, Factor.packed, sh_eq]
  have hdecode := decode_eq_of_eval 161 f.packed (by decide) Q hQ hbd hval
  constructor
  · intro k
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    rw [← decodeReal_coeff 161 f.packed k (by decide), decodeReal, hdecode,
      Polynomial.coeff_map, eq_intCast]
    simp only [Q, tri, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
    split_ifs <;> (push_cast; linarith only [ha, hc, he])
  · simpa [tri] using hu

def ratTilt (n q : ℕ) : ℝ := (n : ℝ) / (q : ℝ)

lemma ratTilt_nonneg (n q : ℕ) : 0 ≤ ratTilt n q := by unfold ratTilt; positivity

lemma ratTilt_square (n q : ℕ) : ratTilt (n * n) (q * q) = (ratTilt n q)^2 := by
  simp only [ratTilt, Nat.cast_mul, pow_two]
  ring

theorem squareFactor_rep (n q w r : ℕ) (hq : 0 < q) :
    let f := squareFactor n q w (decide (r ≠ 0))
    (WState.mk 0 f.packed f.up true).Rep ((localFactor r (ratTilt n q)).comp (X^w)) := by
  dsimp only
  let z := ratTilt n q
  let a := ((1 + z)^2)⁻¹
  let c := if r = 0 then 0 else 2 * z * a
  let e := z^2 * a
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnq : 0 < (n : ℝ) + (q : ℝ) := by positivity
  have hz : 0 ≤ z := ratTilt_nonneg _ _
  have hden : 0 < (n + q)^2 := by positivity
  have ha : ((q : ℝ)^2) / ((n : ℝ) + (q : ℝ))^2 = a := by
    dsimp [a, z, ratTilt]; field_simp [hqR.ne', hnq.ne']; ring
  have he : ((n : ℝ)^2) / ((n : ℝ) + (q : ℝ))^2 = e := by
    dsimp [e, a, z, ratTilt]; field_simp [hqR.ne', hnq.ne']; ring
  have hmid : (2 * (n : ℝ) * (q : ℝ)) / ((n : ℝ) + (q : ℝ))^2 = 2 * z * a := by
    dsimp [a, z, ratTilt]; field_simp [hqR.ne', hnq.ne']; ring
  have hshape : (localFactor r z).comp (X^w) = tri a c e w := by
    rw [localFactor_expanded]
    simp [tri, a, c, e, add_comp, mul_comp, C_comp, X_comp, pow_comp,
      ← pow_mul, Nat.mul_comm w 2]
  rw [hshape]
  apply factor_rep
  · have h := floor_ratio (S * q^2) ((n + q)^2) hden
    push_cast at h
    rw [mul_div_assoc, ha] at h
    simpa [squareFactor] using h
  · by_cases hr : r = 0
    · simp [squareFactor, hr, c]
    · have h := floor_ratio (S * (2 * n * q)) ((n + q)^2) hden
      push_cast at h
      rw [mul_div_assoc, hmid] at h
      simpa [squareFactor, hr, c, mul_assoc] using h
  · have h := floor_ratio (S * n^2) ((n + q)^2) hden
    push_cast at h
    rw [mul_div_assoc, he] at h
    simpa [squareFactor] using h
  · have hm := (localFactor_mass r z hz).2
    have hme : polyMass (localFactor r z) = a + c + e := by
      rw [localFactor_expanded]; simp [polyMass, a, c, e]
    linarith only [hm, hme]
  · by_cases hr : r = 0
    · have h := ceilDiv_cast (S * (q^2 + n^2)) ((n + q)^2) hden
      push_cast at h
      have hsum : a + c + e = ((q : ℝ)^2 + (n : ℝ)^2) / ((n : ℝ) + (q : ℝ))^2 := by
        dsimp [c]; rw [ite_eq_left hr, ← ha, ← he]; ring
      rw [mul_div_assoc, ← hsum] at h
      simpa [squareFactor, hr] using h
    · have hsum : a + c + e = 1 := by
        dsimp [c]; rw [ite_eq_right hr, ← hmid, ← ha, ← he]
        field_simp [hnq.ne']; ring
      simp [squareFactor, hr, hsum]

def bernPoly (z : ℝ) : ℝ[X] := C ((1 + z)⁻¹) + C (z * (1 + z)⁻¹) * X

theorem bernFactor_rep (n q w : ℕ) (hq : 0 < q) :
    let f := bernFactor n q w
    (WState.mk 0 f.packed f.up true).Rep ((bernPoly (ratTilt n q)).comp (X^w)) := by
  dsimp only
  let z := ratTilt n q
  let a := (1 + z)⁻¹
  let c := z * (1 + z)⁻¹
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnq : 0 < (n : ℝ) + (q : ℝ) := by positivity
  have hden : 0 < n + q := by omega
  have ha : (q : ℝ) / ((n : ℝ) + (q : ℝ)) = a := by
    dsimp [a, z, ratTilt]; field_simp [hqR.ne', hnq.ne']; ring
  have hc : (n : ℝ) / ((n : ℝ) + (q : ℝ)) = c := by
    dsimp [c, z, ratTilt]; field_simp [hqR.ne', hnq.ne']; ring
  have hshape : (bernPoly z).comp (X^w) = tri a c 0 w := by
    simp [bernPoly, tri, a, c, add_comp, mul_comp, C_comp, X_comp]
  rw [hshape]
  apply factor_rep
  · have h := floor_ratio (S * q) (n + q) hden
    push_cast at h
    rw [mul_div_assoc, ha] at h
    simpa [bernFactor] using h
  · have h := floor_ratio (S * n) (n + q) hden
    push_cast at h
    rw [mul_div_assoc, hc] at h
    simpa [bernFactor] using h
  · simp [bernFactor]
  · have hsum : a + c + 0 = 1 := by
      rw [← ha, ← hc]; field_simp [hnq.ne']; ring
    linarith only [hsum]
  · have hsum : a + c + 0 = 1 := by
      rw [← ha, ← hc]; field_simp [hnq.ne']; ring
    simp [bernFactor, hsum]

private lemma bernPoly_comp_sq (z : ℝ) :
    C ((1 + z^2)⁻¹) * (1 + (C z * X)^2) =
      (bernPoly (z^2)).comp (X^2) := by
  simp only [bernPoly, add_comp, mul_comp, C_comp, X_comp]
  rw [mul_pow, ← map_pow, mul_add, mul_one, ← mul_assoc, ← map_mul,
    mul_comm ((1 + z^2)⁻¹) (z^2)]

lemma normJump_even (m : ℕ) (z : ℝ) (h : m % 2 = 0) :
    normJump m z = (bernPoly (z^2)).comp (X^2) := by
  have hj := jump_even_local m h
  have hmass : SourcePathKernel.mass z (jump m) = 1 + z^2 := by
    rw [← polyMass_tiltedPoly, hj, tiltedPoly_one_add_X_sq]
    simp [polyMass]
  unfold normJump
  rw [hmass, hj, tiltedPoly_one_add_X_sq]
  exact bernPoly_comp_sq z

lemma normJump_odd (m : ℕ) (z : ℝ) (_hz : 0 ≤ z) (h : m % 2 ≠ 0) :
    normJump m z = (bernPoly (z^2)).comp (X^2) * (normJump (m / 2) (z^2)).comp (X^2) := by
  have hj := jump_odd_local m h
  have hmass : SourcePathKernel.mass z (jump m) =
      (1 + z^2) * SourcePathKernel.mass (z^2) (jump (m / 2)) := by
    rw [← polyMass_tiltedPoly, hj, tiltedPoly_mul, polyMass_mul, tiltedPoly_one_add_X_sq,
      tiltedPoly_comp_X_sq, polyMass_comp_X_pow, polyMass_tiltedPoly]
    simp [polyMass]
  unfold normJump
  rw [hmass, mul_inv, map_mul, hj, tiltedPoly_mul, tiltedPoly_one_add_X_sq,
    tiltedPoly_comp_X_sq, mul_comp, C_comp]
  rw [← bernPoly_comp_sq]
  exact mul_mul_mul_comm
    (C ((1 + z^2)⁻¹))
    (C ((SourcePathKernel.mass (z^2) (jump (m / 2)))⁻¹))
    (1 + (C z * X)^2)
    ((tiltedPoly (jump (m / 2)) (z^2)).comp (X^2))

end

#print axioms Factor.raw_eq
#print axioms WState.trim_rep
#print axioms WState.mul_rep
#print axioms WState.apply_rep
#print axioms WState.add_rep
#print axioms squareFactor_rep
#print axioms bernFactor_rep
#print axioms normJump_odd

end Swarm.BBFM7.CentralWindowedCarry
