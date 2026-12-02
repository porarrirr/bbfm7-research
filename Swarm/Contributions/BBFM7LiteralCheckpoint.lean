import Swarm.Contributions.BBFM7LazyCarryBase

namespace Swarm.BBFM7.LazyCarry
namespace LiteralCheckpoint

deriving instance DecidableEq for Entry
deriving instance DecidableEq for Stream

/-- A forward transition returns both complete states and the accumulated
exact row test. The prefix-only mode advances states without testing rows
already covered by the closed source_through257 theorem. -/
def run (b N : ℕ) (check : Bool) :
    ℕ → ℕ → Stream → Stream → Bool → Stream × Stream × Bool
  | 0, _, ms, vs, ok => (ms, vs, ok)
  | n+1, m, ms, vs, ok =>
    let ms' := ms.step 1 0 m
    let vs' := vs.step b (b^N) m
    let test := if check then
      (if 3≤m+1 then fastCheckExact (m+1) b N ms'.root vs'.root else true)
      else true
    run b N check n (m+1) ms' vs' (ok && test)

theorem run_ms (b N : ℕ) (check : Bool) (n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (run b N check n m ms vs ok).1 = advance 1 0 n m ms := by
  induction n generalizing m ms vs ok with
  | zero => rfl
  | succ n ih => simp [run, advance, ih]

theorem run_vs (b N : ℕ) (check : Bool) (n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (run b N check n m ms vs ok).2.1 = advance b (b^N) n m vs := by
  induction n generalizing m ms vs ok with
  | zero => rfl
  | succ n ih => simp [run, advance, ih]

theorem run_bool (b N n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (run b N true n m ms vs ok).2.2 = (ok && replayExact b N n m ms vs) := by
  induction n generalizing m ms vs ok with
  | zero => simp [run, replayExact]
  | succ n ih => simp [run, replayExact, ih, Bool.and_assoc]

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

end LiteralCheckpoint
end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.LiteralCheckpoint.checked_range
#print axioms Swarm.BBFM7.LazyCarry.LiteralCheckpoint.chain_advance
