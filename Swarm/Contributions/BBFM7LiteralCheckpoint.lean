import Swarm.Contributions.BBFM7LazyCarryShiftAdd

namespace Swarm.BBFM7.LazyCarry
namespace LiteralCheckpoint

deriving instance DecidableEq for Entry
deriving instance DecidableEq for Stream

/-- A forward transition returns both complete states and the accumulated
exact row test. The prefix-only mode advances states without testing rows
already covered by the closed source_through257 theorem. -/
def runOriginal (b N : ℕ) (check : Bool) :
    ℕ → ℕ → Stream → Stream → Bool → Stream × Stream × Bool
  | 0, _, ms, vs, ok => (ms, vs, ok)
  | n+1, m, ms, vs, ok =>
    let ms' := ms.step 1 0 m
    let vs' := vs.step b (b^N) m
    let test := if check then
      (if 3≤m+1 then fastCheckExact (m+1) b N ms'.root vs'.root else true)
      else true
    runOriginal b N check n (m+1) ms' vs' (ok && test)

/-- Drop-in binary implementation with the original complete state and
exact two-halo row test. No invariant is needed for the equality:
even arbitrary malformed states are mapped identically. -/
def runFast (p N : ℕ) (check : Bool) :
    ℕ → ℕ → Stream → Stream → Bool → Stream × Stream × Bool
  | 0,_,ms,vs,ok => (ms,vs,ok)
  | n+1,m,ms,vs,ok =>
    let ms' := ms.step 1 0 m
    let vs' := ShiftAdd.stepBits p (p*N) m vs
    let test := if check then
      (if 3≤m+1 then RollingBits.fastBits p (m+1) N ms'.root vs'.root else true)
      else true
    runFast p N check n (m+1) ms' vs' (ok && test)

theorem runFast_eq (p N : ℕ) (check : Bool) (n m : ℕ) (ms vs : Stream) (ok : Bool) :
    runFast p N check n m ms vs ok = runOriginal (2^p) N check n m ms vs ok := by
  induction n generalizing m ms vs ok with
  | zero => rfl
  | succ n ih =>
    simp only [runFast,runOriginal,ShiftAdd.stepBits_eq,Nat.pow_mul,RollingBits.fastBits_eq,ih]

/-- Structural binary length; `Nat.log2` uses well-founded recursion,
which the kernel does not unfold efficiently. -/
def bitLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, b => if b ≤ 1 then 0 else bitLen f (b >>> 1) + 1

def run (b N : ℕ) (check : Bool) (n m : ℕ) (ms vs : Stream) (ok : Bool) :=
  if b = 1 <<< bitLen b b then runFast (bitLen b b) N check n m ms vs ok
  else runOriginal b N check n m ms vs ok

theorem run_eq_original (b N : ℕ) (check : Bool) (n m : ℕ) (ms vs : Stream) (ok : Bool) :
    run b N check n m ms vs ok = runOriginal b N check n m ms vs ok := by
  unfold run
  split
  · rename_i h
    have hb : b=2^bitLen b b := by simpa only [Nat.shiftLeft_eq,Nat.one_mul] using h
    rw [runFast_eq,← hb]
  · rfl

theorem run_ms (b N : ℕ) (check : Bool) (n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (run b N check n m ms vs ok).1 = advance 1 0 n m ms := by
  rw [run_eq_original]
  induction n generalizing m ms vs ok with
  | zero => rfl
  | succ n ih => simp [runOriginal, advance, ih]

theorem run_vs (b N : ℕ) (check : Bool) (n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (run b N check n m ms vs ok).2.1 = advance b (b^N) n m vs := by
  rw [run_eq_original]
  induction n generalizing m ms vs ok with
  | zero => rfl
  | succ n ih => simp [runOriginal, advance, ih]

theorem run_bool (b N n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (run b N true n m ms vs ok).2.2 = (ok && replayExact b N n m ms vs) := by
  rw [run_eq_original]
  induction n generalizing m ms vs ok with
  | zero => simp [runOriginal, replayExact]
  | succ n ih => simp [runOriginal, replayExact, ih, Bool.and_assoc]

theorem mass_step (b N : ℕ) (check : Bool) (n m : ℕ)
    (ms vs ms' vs' : Stream)
    (h : run b N check n m ms vs true = (ms', vs', true)) :
    advance 1 0 n m ms = ms' := by
  rw [← run_ms b N check n m ms vs true, h]

theorem value_step (b N : ℕ) (check : Bool) (n m : ℕ)
    (ms vs ms' vs' : Stream)
    (h : run b N check n m ms vs true = (ms', vs', true)) :
    advance b (b^N) n m vs = vs' := by
  rw [← run_vs b N check n m ms vs true, h]

theorem accepted (b N n m : ℕ) (ms vs ms' vs' : Stream)
    (h : run b N true n m ms vs true = (ms', vs', true)) :
    replay b N n m ms vs = true := by
  rw [replay_eq_exact]
  have hh := run_bool b N n m ms vs true
  rw [h] at hh
  simpa using hh.symm

/-- Prefix reachability is propagated by proofs of complete state equality,
not by executing advance from zero in each new proof. -/
theorem chain_advance (b C m n d : ℕ) (s t : Stream)
    (hs : advance b C m 0 (Stream.start b C d)=s)
    (ht : advance b C n m s=t) :
    advance b C (m+n) 0 (Stream.start b C d)=t := by
  rw [advance_append_checked b C m n 0, Nat.zero_add, hs, ht]

/-- Shared wrappers keep the concrete radix and modulus syntactically
identical at checkpoint theorem applications, rather than asking the
elaborator to normalize a multi-million-bit exponent. -/
def radixAt (p : ℕ) : ℕ := 2^p
def modulusAt (p N : ℕ) : ℕ := (radixAt p)^N

/-- Value step stated with the shared symbolic modulus, so checkpoint
applications never unify a literal power with `modulusAt`. -/
theorem value_step_at (p N : ℕ) (check : Bool) (n m : ℕ)
    (ms vs ms' vs' : Stream)
    (h : run (radixAt p) N check n m ms vs true = (ms', vs', true)) :
    advance (radixAt p) (modulusAt p N) n m vs = vs' :=
  value_step (radixAt p) N check n m ms vs ms' vs' h

theorem checked_range (lo len p N d : ℕ) (ms vs : Stream)
    (hm : advance 1 0 lo 0 (Stream.start 1 0 d)=ms)
    (hv : advance (radixAt p) (modulusAt p N) lo 0 (Stream.start (radixAt p) (modulusAt p N) d)=vs)
    (h : replay (radixAt p) N len lo ms vs=true) :
    rangeCertificate lo (lo+len) p N d=true := by
  have he : lo+len-lo=len := by omega
  -- Expose all four let bindings before rewriting either state.
  change replay (radixAt p) N (lo+len-lo) lo
    (advance 1 0 lo 0 (Stream.start 1 0 d))
    (advance (radixAt p) (modulusAt p N) lo 0 (Stream.start (radixAt p) (modulusAt p N) d)) = true
  rw [he, hm, hv]
  exact h

/-- Sparse decoding by bit slices instead of exponentiation and division by
large powers. The complete decoded state is checked by run equality; this
decoder is not an independent acceptance premise. -/
def spread (src dst : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x =>
    if x=0 then 0 else
      let t := 2^h
      let hi := x >>> (src*t)
      let lo := x - (hi <<< (src*t))
      spread src dst h lo + (spread src dst h hi <<< (dst*t))

/-- Bounded repeated squaring for the smoothing part of a sparse child. -/
def modPow (a C : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%C
  | d+1, q =>
    let x := modPow a C d (q/2)
    let y := (x*x)%C
    if q%2=0 then y else (a*y)%C

/-- Same bounded modular squaring, with bit slicing for a power-of-two
modulus. No new trusted decoder result is needed. -/
def modPowBits (W a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => RollingBits.clip W 1
  | d+1, q =>
    let x := modPowBits W a d (q/2)
    let y := RollingBits.clip W (x*x)
    if q%2=0 then y else RollingBits.clip W (a*y)

theorem modPowBits_eq (W a d q : ℕ) :
    modPowBits W a d q = modPow a (2^W) d q := by
  induction d generalizing q with
  | zero => simp [modPowBits,modPow,RollingBits.clip_eq]
  | succ d ih => simp only [modPowBits,modPow,RollingBits.clip_eq,ih]

end LiteralCheckpoint
end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.LiteralCheckpoint.checked_range
#print axioms Swarm.BBFM7.LazyCarry.LiteralCheckpoint.chain_advance

#print axioms Swarm.BBFM7.LazyCarry.LiteralCheckpoint.run_eq_original
#print axioms Swarm.BBFM7.LazyCarry.LiteralCheckpoint.modPowBits_eq
