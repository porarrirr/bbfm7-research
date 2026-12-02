import Swarm.Contributions.BBFM7LazyCarryRollingBits

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.BBFM7.LazyCarry.ShiftAdd
open RollingBits (clip clip_eq)
open Swarm.BBFM7.LazyExactPacked (jumpApply)

/-- All products in the carry mask are shifts by a binary digit position. -/
def shiftAdd (w x : ℕ) : ℕ := x + (x <<< w)

theorem shiftAdd_eq (w x : ℕ) : shiftAdd w x = (1+2^w)*x := by
  rw [shiftAdd, Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2^w) x]

theorem shiftAdd_mod (W w x : ℕ) :
    clip W (shiftAdd w (x % 2^W)) = ((1+2^w)*x)%2^W := by
  rw [clip_eq, shiftAdd_eq, Nat.mul_mod_mod]

def smooth (W w : ℕ) : ℕ → ℕ → ℕ
  | 0,x => clip W x
  | n+1,x => clip W (shiftAdd w (smooth W w n x))

theorem smooth_eq (W w n x : ℕ) :
    smooth W w n x = ((1+2^w)^n*x)%2^W := by
  induction n with
  | zero => simp [smooth, clip_eq]
  | succ n ih =>
    rw [smooth, ih, shiftAdd_mod, Nat.pow_succ', Nat.mul_assoc]

/-- Apply an entire symbolic smoothing power without materializing the
power itself. The intermediate word is clipped after each elementary mask.
This alternative is useful for sparse small powers; it is not yet a
whole-range resource benchmark. -/
def factorPowerApply (W : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,p,q,x => smooth W p (2*q) x
  | r+1,p,q,x => smooth W p (2^(r+2)*q) (factorPowerApply W r (p*2) q x)

theorem factorPowerApply_eq (W r p q x : ℕ) :
    factorPowerApply W r p q x = (factor r (2^p)^q*x)%2^W := by
  induction r generalizing p with
  | zero => rw [factorPowerApply, smooth_eq, factor, Nat.pow_mul]
  | succ r ih =>
    rw [factorPowerApply, smooth_eq, ih, Nat.mul_mod_mod, factor,
      Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc]

def jumpBits (W w : ℕ) : ℕ → ℕ → ℕ
  | 0,x => clip W x
  | t+1,x => clip W (shiftAdd (w*2^t) (jumpBits W w t x))

theorem jumpBits_eq (W w t x : ℕ) :
    jumpBits W w t x = jumpApply (2^w) t x % 2^W := by
  induction t with
  | zero => simp [jumpBits, jumpApply, clip_eq]
  | succ t ih =>
    rw [jumpBits, ih, shiftAdd_mod, jumpApply, Nat.add_mul, Nat.one_mul,
      Nat.mul_comm (2^(w*2^t)), Nat.pow_mul]

theorem jumpBits_mod (W p q x : ℕ) :
    jumpBits W (p*2) (padicValNat 2 (q+1)+1) x =
      jumpMod (2^p) (2^W) q x := by
  rw [jumpBits_eq,jumpMod,Nat.pow_mul]

/-- Split a stored factor into radix digits; multiply only by small
digits and shift the partial products. Fuel exhaustion has an exact
fallback, not a missing acceptance condition. This works on arbitrary
inputs, including malformed checkpoint states. -/
def mulDigits (W p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,f,x => clip W (f*x)
  | n+1,f,x =>
    let lo := clip p f
    let hi := f >>> p
    if hi=0 then clip W (lo*x)
    else clip W (lo*x + (mulDigits W p n hi x <<< p))

theorem mulDigits_eq (W p n f x : ℕ) :
    mulDigits W p n f x = f*x % 2^W := by
  induction n generalizing f with
  | zero => simp [mulDigits, clip_eq]
  | succ n ih =>
    rw [mulDigits]
    split
    · rename_i h
      have hf : clip p f=f := by
        unfold clip
        rw [h]
        simp
      rw [hf,clip_eq]
    · rw [clip_eq, ih, Nat.shiftLeft_eq, clip_eq, Nat.shiftRight_eq_div_pow]
      have hf := Nat.mod_add_div f (2^p)
      calc
        _ = ((f%2^p)*x+(f/2^p*x)*2^p)%2^W := by
          rw [Nat.add_mod ((f%2^p)*x), Nat.mod_mul_mod, ← Nat.add_mod]
        _ = (f*x)%2^W := by
          congr 1
          rw [Nat.mul_right_comm (f/2^p) x (2^p), ← Nat.add_mul]
          congr 1
          simpa only [Nat.mul_comm (f/2^p) (2^p)] using hf

/-- The two hottest layers use digit splitting: layer zero has factor
(1+b)^2, layer one has (1+b)^4(1+b^2)^2. Higher layers retain exact
multiplication as a fallback. Every dyadic carry uses shift/add. -/
def updateBits (p W : ℕ) : ℕ → ℕ → List Entry → List Entry
  | _,_,[] => []
  | r,q,e::es =>
    let tail := if q%2=0 then es else updateBits p W (r+1) (q/2) es
    let pre := mulDigits W p (if r=0 then 2 else if r=1 then 8 else 0) e.fixedFactor e.word
    let v := if q%2=0 then pre else
      clip W (jumpBits W ((p*2^(r+1))*2) (padicValNat 2 (q/2+1)+1) pre +
        (tail.headD (defaultEntry (1<<<W))).word)
    ⟨v,e.fixedFactor⟩::tail

theorem updateBits_eq (p W r q : ℕ) (es : List Entry) :
    updateBits p W r q es = update (2^p) (2^W) r q es := by
  induction es generalizing r q with
  | nil => rfl
  | cons e es ih =>
    by_cases he : q%2=0
    · simp only [updateBits,update,he,ite_true,mulDigits_eq]
    · simp only [updateBits,update,he,ite_false,ih,mulDigits_eq,
        jumpBits_mod,Nat.pow_mul,clip_eq,Nat.shiftLeft_eq,Nat.one_mul]

def stepBits (p W m : ℕ) (s : Stream) : Stream :=
  let es := updateBits p W 0 m s.cache
  ⟨clip W (jumpBits W (p*2) (padicValNat 2 (m+1)+1) s.root+
    (es.headD (defaultEntry (1<<<W))).word),es⟩

theorem stepBits_eq (p W m : ℕ) (s : Stream) :
    stepBits p W m s = s.step (2^p) (2^W) m := by
  simp only [stepBits,Stream.step,updateBits_eq,jumpBits_mod,clip_eq,
    Nat.shiftLeft_eq,Nat.one_mul]

/-- Exact equality is compositional in low and high bit slices.
The high slice is not omitted; a split certificate cannot hide a
mismatch outside its checked low block. -/
theorem split_word_eq (w x y : ℕ)
    (hlo : clip w x=clip w y) (hhi : x>>>w=y>>>w) : x=y := by
  simp only [clip_eq] at hlo
  simp only [Nat.shiftRight_eq_div_pow] at hhi
  have hx := Nat.mod_add_div x (2^w)
  have hy := Nat.mod_add_div y (2^w)
  rw [hlo,hhi] at hx
  exact hx.symm.trans hy

/-- A genuinely full, carry-free source core at any old radix can be
reused at a new radix without regenerating the source recurrence.
The full-word bound is essential: a truncated lower-half snapshot
cannot be silently treated as a full source core. -/
theorem packed_radix_transfer (m b t target : ℕ)
    (hm : packedEven m 1<b) (hv : packedEven m b < b^(2^t)) :
    packedEven m target =
      Nat.ofDigits target (LazyExactPacked.decode b t (packedEven m b)) := by
  let ds := LazyExactPacked.decode b t (packedEven m b)
  have hb : 0<b := by omega
  have he : listPoly ds=numB (2*m) :=
    numB_eq_of_packed m b ds hm
      (LazyExactPacked.decode_bound b t _ hb)
      (LazyExactPacked.decode_value b t _ hb hv)
  have hh : ((Nat.ofDigits target ds : ℕ):ℤ)=(packedEven m target:ℤ) := by
    rw [← listPoly_eval,he,numB_eval_packed]
  exact_mod_cast hh.symm

end Swarm.BBFM7.LazyCarry.ShiftAdd

#print axioms Swarm.BBFM7.LazyCarry.ShiftAdd.factorPowerApply_eq
#print axioms Swarm.BBFM7.LazyCarry.ShiftAdd.stepBits_eq
#print axioms Swarm.BBFM7.LazyCarry.ShiftAdd.split_word_eq
#print axioms Swarm.BBFM7.LazyCarry.ShiftAdd.packed_radix_transfer
