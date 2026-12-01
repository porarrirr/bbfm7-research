import BBFM.Binary.Unimodality.PackedBinary
import Mathlib.Tactic

/-!
Exact prefix arithmetic for reflected packed rows. The high half is not
materialized: a symmetric mask needs only a short reflected halo at the
new center, and all its shifted input terms already lie in the old half.
-/

namespace Swarm.BBFM7.HalfPacked

def digit (b v k : ℕ) : ℕ := v / b^k % b

theorem prefix_succ (b v n : ℕ) (hb : 0 < b) :
    v % b^(n+1) = v % b^n + b^n * digit b v n := by
  let a := v % b^n
  let q := v / b^n
  have ha : a < b^n := Nat.mod_lt _ (pow_pos hb _)
  have hq : q%b < b := Nat.mod_lt _ hb
  have hv : v = a + b^n*q := (Nat.mod_add_div v (b^n)).symm
  have hsmall : a+b^n*(q%b) < b^n*b := by
    calc
      a+b^n*(q%b) < b^n+b^n*(q%b) := Nat.add_lt_add_right ha _
      _ = b^n*(q%b+1) := by ring
      _ ≤ b^n*b := Nat.mul_le_mul_left _ (by omega)
  have he : v = (a+b^n*(q%b))+(b^n*b)*(q/b) := by
    calc
      v = a+b^n*q := hv
      _ = a+b^n*(q%b+b*(q/b)) :=
        congrArg (fun z : ℕ => a+b^n*z) (Nat.mod_add_div q b).symm
      _ = _ := by ring
  change v % b^(n+1) = a+b^n*(q%b)
  rw [pow_succ, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

theorem digit_mod (b v d k : ℕ) (hb : 0 < b) (hk : k < d) :
    digit b (v%b^d) k = digit b v k := by
  have h0 := Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow b (show k ≤ d by omega))
  have h1 := Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow b (show k+1 ≤ d by omega))
  have ha := prefix_succ b (v%b^d) k hb
  rw [h0,h1] at ha
  have hv := prefix_succ b v k hb
  apply Nat.mul_left_cancel (pow_pos hb k)
  omega

theorem digit_div (b v n k : ℕ) :
    digit b (v/b^n) k = digit b v (n+k) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, pow_add]

/-- The logical, low-to-high reflected halo, excluding the old center. -/
def haloSlow (b c a : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => haloSlow b c a w +
      b^w * (if w+1 ≤ c then digit b a (c-(w+1)) else 0)

/-- Reverse exactly n radix digits. Higher digits are ignored. -/
def reverseDigits (b : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => (x%b)*b^n + reverseDigits b n (x/b)

theorem haloSlow_trim (b c a w : ℕ) :
    haloSlow b c a w = haloSlow b c a (min w c) := by
  induction w with
  | zero => simp [haloSlow]
  | succ w ih =>
    by_cases h : w+1 ≤ c
    · rw [min_eq_left h]
    · have hc : c ≤ w := by omega
      rw [min_eq_right (by omega : c ≤ w+1), haloSlow, ite_eq_right h,
        mul_zero, add_zero, ih, min_eq_right hc]

theorem reverseDigits_eq (b c a w : ℕ) (hw : w ≤ c) :
    reverseDigits b w (a/b^(c-w)) = haloSlow b c a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hsmall : w ≤ c := by omega
    rw [reverseDigits, haloSlow, ite_eq_left hw, digit,
      Nat.div_div_eq_div_mul, ← pow_succ,
      show c-(w+1)+1=c-w by omega, ih hsmall]
    ring

/-- Compute the halo after a single extraction of a short slice of the
old word, rather than dividing the full word separately at every digit. -/
def halo (b c a w : ℕ) : ℕ :=
  reverseDigits b (min w c) (a/b^(c-min w c))

theorem halo_eq (b c a w : ℕ) :
    halo b c a w = haloSlow b c a w := by
  rw [halo, reverseDigits_eq b c a _ (min_le_right _ _)]
  exact (haloSlow_trim b c a w).symm

def extend (b c a w : ℕ) : ℕ := a + halo b c a w * b^(c+1)

/-- Exact extension of a low prefix of a carry-free symmetric word.
The reflection property concerns the actual full digits, not an
approximate or assumed value for the new half. -/
theorem extend_correct (b c a v w : ℕ) (hb : 0 < b)
    (ha : a = v%b^(c+1))
    (href : ∀ j : ℕ, digit b v (c+j+1) =
      if j+1 ≤ c then digit b v (c-(j+1)) else 0) :
    extend b c a w = v%b^(c+w+1) := by
  rw [extend, halo_eq]
  induction w with
  | zero => simpa [haloSlow] using ha
  | succ w ih =>
    have hd : (if w+1 ≤ c then digit b a (c-(w+1)) else 0) =
        digit b v (c+w+1) := by
      rw [href w]
      by_cases h : w+1 ≤ c
      · rw [ite_eq_left h, ite_eq_left h, ha, digit_mod b v (c+1) _ hb (by omega)]
      · rw [ite_eq_right h, ite_eq_right h]
    calc
      a+haloSlow b c a (w+1)*b^(c+1) =
          (a+haloSlow b c a w*b^(c+1))+b^(c+w+1)*digit b v (c+w+1) := by
            rw [haloSlow, hd, show c+w+1=w+(c+1) by omega, pow_add]
            ring
      _ = v%b^(c+w+1)+b^(c+w+1)*digit b v (c+w+1) := by rw [ih]
      _ = v%b^(c+(w+1)+1) := by
        rw [show c+(w+1)+1=(c+w+1)+1 by omega, prefix_succ b v (c+w+1) hb]

theorem shifted_prefix_mod (b v n j d : ℕ) (h : d ≤ j+n) :
    (b^j*(v%b^n))%b^d = (b^j*v)%b^d := by
  obtain ⟨t, ht⟩ := Nat.pow_dvd_pow b h
  have he : b^j*v = b^j*(v%b^n)+b^d*(t*(v/b^n)) := by
    conv_lhs => rw [← Nat.mod_add_div v (b^n)]
    rw [mul_add, ← mul_assoc, ← pow_add, ht, mul_assoc]
  rw [he,Nat.add_mul_mod_self_left]

theorem add_mod_congr (M a a' b b' : ℕ)
    (ha : a%M=a'%M) (hb : b%M=b'%M) :
    (a+b)%M=(a'+b')%M := by
  rw [Nat.add_mod a b M, Nat.add_mod a' b' M,ha,hb]

theorem mul_mod_congr (M a a' b b' : ℕ)
    (ha : a%M=a'%M) (hb : b%M=b'%M) :
    (a*b)%M=(a'*b')%M := by
  rw [Nat.mul_mod a b M, Nat.mul_mod a' b' M,ha,hb]

/-- General symmetric mask 1+tX^w+X^(2w). At t=0 it is a pair and at
t=2 it is a square. The far shift is clipped before shifting. -/
def maskWord (b c w a t : ℕ) : ℕ :=
  (extend b c a w + (a%b^(c+1-w))*b^(2*w) + t*a*b^w)%b^(c+w+1)

theorem maskWord_correct (b c w a v t : ℕ) (hb : 0 < b)
    (ha : a = v%b^(c+1))
    (href : ∀ j : ℕ, digit b v (c+j+1) =
      if j+1 ≤ c then digit b v (c-(j+1)) else 0) :
    maskWord b c w a t = ((1+b^(2*w)+t*b^w)*v)%b^(c+w+1) := by
  let M := b^(c+w+1)
  have he : (extend b c a w)%M=v%M := by
    rw [extend_correct b c a v w hb ha href]
    exact Nat.mod_mod _ _
  have hclip : a%b^(c+1-w)=v%b^(c+1-w) := by
    rw [ha, Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow b (by omega : c+1-w ≤ c+1))]
  have hfar : ((a%b^(c+1-w))*b^(2*w))%M=(v*b^(2*w))%M := by
    rw [hclip, mul_comm (v%b^(c+1-w)),mul_comm v]
    exact shifted_prefix_mod b v (c+1-w) (2*w) (c+w+1) (by omega)
  have hnear : (a*b^w)%M=(v*b^w)%M := by
    rw [ha,mul_comm (v%b^(c+1)),mul_comm v]
    exact shifted_prefix_mod b v (c+1) w (c+w+1) (by omega)
  have hmiddle : (t*a*b^w)%M=(t*v*b^w)%M := by
    rw [mul_assoc,mul_assoc]
    exact mul_mod_congr M t t (a*b^w) (v*b^w) rfl hnear
  change (extend b c a w+(a%b^(c+1-w))*b^(2*w)+t*a*b^w)%M =
    ((1+b^(2*w)+t*b^w)*v)%M
  rw [show (1+b^(2*w)+t*b^w)*v=v+v*b^(2*w)+t*v*b^w by ring]
  exact add_mod_congr M _ _ _ _
    (add_mod_congr M _ _ _ _ he hfar) hmiddle

/-- Kernel bit operations on a power-of-two radix, not giant
polynomial-by-polynomial multiplication. -/
def fastMaskWord (p c w a t : ℕ) : ℕ :=
  let h := min w c
  let ext := a + (reverseDigits (2^p) h (a >>> (p*(c-h))) <<< (p*(c+1)))
  let far := (a &&& (2^(p*(c+1-w))-1)) <<< (p*(2*w))
  let middle := (t*a) <<< (p*w)
  (ext+far+middle) &&& (2^(p*(c+w+1))-1)

theorem fastMaskWord_eq (p c w a t : ℕ) :
    fastMaskWord p c w a t = maskWord (2^p) c w a t := by
  simp only [fastMaskWord, maskWord, extend, halo, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  simp only [pow_mul]

end Swarm.BBFM7.HalfPacked

#print axioms Swarm.BBFM7.HalfPacked.extend_correct
#print axioms Swarm.BBFM7.HalfPacked.maskWord_correct
#print axioms Swarm.BBFM7.HalfPacked.fastMaskWord_eq
