import Swarm.Contributions.BBFM7LazyCarryBase

namespace Swarm.BBFM7.LazyCarry.RollingBits

/-- Cut a binary word without constructing a large radix power or performing
a general large-integer division. -/
def clip (w x : ℕ) : ℕ := x - ((x >>> w) <<< w)

theorem clip_eq (w x : ℕ) : clip w x = x % 2^w := by
  unfold clip
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h := Nat.mod_add_div x (2^w)
  rw [Nat.mul_comm (2^w)] at h
  omega

def bitDigit (p x i : ℕ) : ℕ := clip p (x >>> (p*i))

theorem bitDigit_eq (p x i : ℕ) :
    bitDigit p x i = WholewordFinite.digit (2^p) x i := by
  simp only [bitDigit, clip_eq, Nat.shiftRight_eq_div_pow, pow_mul,
    WholewordFinite.digit]

/-- Exact lower-half checker with the same two-digit boundary halos as
the audited tree, using bit slices instead of divisions by radix powers. -/
def bitTree (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,n,x =>
    if n=0 then true else exactTriple (bitDigit p x 0)
      (bitDigit p x 1) (bitDigit p x 2)
  | t+1,n,x =>
    if n=0 then true else
      let h := 2^t
      bitTree p t (min n h) (clip (p*(h+2)) x) &&
        bitTree p t (n-h) (x >>> (p*h))

theorem bitTree_eq (p t n x : ℕ) :
    bitTree p t n x = exactTree (2^p) t n x := by
  induction t generalizing n x with
  | zero => simp only [bitTree, exactTree, bitDigit_eq]
  | succ t ih =>
    simp only [bitTree, exactTree, ih, clip_eq, Nat.shiftRight_eq_div_pow,
      pow_mul]

def fastBits (p m N mass x : ℕ) : Bool :=
  let c := centerFast 14 (2*m)
  let t := c.log2+1
  decide (2*m<2^14 ∧ c+2≤N) &&
    (decide (mass<2^p ∧ c≤2^t) &&
      bitTree p t c (clip (p*(c+2)) x))

theorem fastBits_eq (p m N mass x : ℕ) :
    fastBits p m N mass x = fastCheckExact m (2^p) N mass x := by
  simp only [fastBits, fastCheckExact, bitTree_eq, clip_eq, pow_mul]

/-- A fused rolling calculation: evaluate each successor only once, and
return both actual successor streams and the exact acceptance. The radix
and modulus are explicit parameters, so the caller shares them across
all iterations. -/
def runAux (p N b C : ℕ) :
    ℕ → ℕ → Stream → Stream → Bool → Stream × Stream × Bool
  | 0,_,ms,vs,ok => (ms,vs,ok)
  | n+1,m,ms,vs,ok =>
    let ms' := ms.step 1 0 m
    let vs' := vs.step b C m
    let good := if 3≤m+1 then fastBits p (m+1) N ms'.root vs'.root else true
    runAux p N b C n (m+1) ms' vs' (ok && good)

theorem runAux_mass (p N b C n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (runAux p N b C n m ms vs ok).1 = advance 1 0 n m ms := by
  induction n generalizing m ms vs ok with
  | zero => rfl
  | succ n ih => simp only [runAux, advance, ih]

theorem runAux_value (p N b C n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (runAux p N b C n m ms vs ok).2.1 = advance b C n m vs := by
  induction n generalizing m ms vs ok with
  | zero => rfl
  | succ n ih => simp only [runAux, advance, ih]

theorem runAux_accept (p N n m : ℕ) (ms vs : Stream) (ok : Bool) :
    (runAux p N (2^p) ((2^p)^N) n m ms vs ok).2.2 =
      (ok && replayExact (2^p) N n m ms vs) := by
  induction n generalizing m ms vs ok with
  | zero => simp [runAux, replayExact]
  | succ n ih =>
    simp only [runAux, replayExact, ih, fastBits_eq, Bool.and_assoc]

def run (p N n m : ℕ) (ms vs : Stream) : Stream × Stream × Bool :=
  runAux p N (1 <<< p) (1 <<< (p*N)) n m ms vs true

theorem run_mass (p N n m : ℕ) (ms vs : Stream) :
    (run p N n m ms vs).1 = advance 1 0 n m ms := by
  unfold run
  exact runAux_mass _ _ _ _ _ _ _ _ _

theorem run_value (p N n m : ℕ) (ms vs : Stream) :
    (run p N n m ms vs).2.1 = advance (2^p) ((2^p)^N) n m vs := by
  simp only [run, Nat.shiftLeft_eq, one_mul, pow_mul, runAux_value]

theorem run_accept (p N n m : ℕ) (ms vs : Stream) :
    (run p N n m ms vs).2.2 = replay (2^p) N n m ms vs := by
  simp only [run, Nat.shiftLeft_eq, one_mul, pow_mul, runAux_accept,
    Bool.true_and, replay_eq_exact]

/-- One checked execution proves the two literal transitions and the
unchanged source-level Boolean. In particular no checkpoint is assumed
correct merely because an external generator supplied it. -/
theorem checked_transition (p N n m : ℕ) (ms vs ms' vs' : Stream)
    (h : run p N n m ms vs = (ms',vs',true)) :
    advance 1 0 n m ms = ms' ∧
      advance (2^p) ((2^p)^N) n m vs = vs' ∧
      replay (2^p) N n m ms vs = true := by
  constructor
  · rw [← run_mass p N n m ms vs, h]
  · constructor
    · rw [← run_value p N n m ms vs, h]
    · rw [← run_accept p N n m ms vs, h]

theorem window_sound (p N n m : ℕ) (ms vs : Stream)
    (hm : ms.Rep 1 0 m) (hv : vs.Rep (2^p) ((2^p)^N) m)
    (hmc : m+n<2^ms.cache.length) (hvc : m+n<2^vs.cache.length)
    (h : (run p N n m ms vs).2.2 = true)
    (j k : ℕ) (hj : 3≤j) (hlo : m<j) (hhi : j≤m+n) (hk : 1≤k) :
    (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1)≤
      ((numB (2*j)).coeff k)^2 := by
  rw [run_accept] at h
  exact replay_sound (2^p) N n m ms vs hm hv hmc hvc h j k hj hlo hhi hk

deriving instance DecidableEq for Entry
deriving instance DecidableEq for Stream

end Swarm.BBFM7.LazyCarry.RollingBits

#print axioms Swarm.BBFM7.LazyCarry.RollingBits.checked_transition
#print axioms Swarm.BBFM7.LazyCarry.RollingBits.window_sound
