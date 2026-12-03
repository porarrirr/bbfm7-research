import Swarm.Contributions.BBFM7LazyCarryBase

namespace Swarm.BBFM7.LazyCarry.BitReplay

open LazyExactPacked (jumpApply)

/-- Extract the lower bits of a packed natural word. -/
def clip (w x : ℕ) : ℕ := x &&& ((1 <<< w) - 1)

theorem clip_eq (w x : ℕ) : clip w x = x % 2^w := by
  simp only [clip, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

def digit (p x i : ℕ) : ℕ := clip p (x >>> (p*i))

theorem digit_eq (p x i : ℕ) : digit p x i = WholewordFinite.digit (2^p) x i := by
  simp only [digit, clip_eq, Nat.shiftRight_eq_div_pow, pow_mul, WholewordFinite.digit]

def bitTree (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,n,x =>
    if n=0 then true else exactTriple (digit p x 0) (digit p x 1) (digit p x 2)
  | t+1,n,x =>
    if n=0 then true else
      let h := 2^t
      bitTree p t (min n h) (clip (p*(h+2)) x) &&
        bitTree p t (n-h) (x >>> (p*h))

theorem bitTree_eq (p t n x : ℕ) : bitTree p t n x = exactTree (2^p) t n x := by
  induction t generalizing n x with
  | zero => simp only [bitTree, exactTree, digit_eq]
  | succ t ih =>
    simp only [bitTree, exactTree, ih, clip_eq, Nat.shiftRight_eq_div_pow, pow_mul]

def check (m p N mass x : ℕ) : Bool :=
  let c := centerFast 14 (2*m)
  let t := c.log2+1
  decide (2*m<2^14 ∧ c+2≤N) &&
    (decide (mass<(1 <<< p) ∧ c≤2^t) &&
      bitTree p t c (clip (p*(c+2)) x))

theorem check_eq (m p N mass x : ℕ) :
    check m p N mass x = fastCheckExact m (2^p) N mass x := by
  simp only [check, fastCheckExact, bitTree_eq, clip_eq, Nat.shiftLeft_eq, Nat.one_mul,
    pow_mul]

/-- The jump factors are shifts and adds at a power-of-two radix. Clip
after each factor so no intermediate carry extends the stored word. -/
def jump (W w : ℕ) : ℕ → ℕ → ℕ
  | 0,x => clip W x
  | t+1,x =>
    let a := jump W w t x
    clip W (a + (a <<< (w*2^t)))

theorem jump_eq (W w t x : ℕ) :
    jump W w t x = jumpApply (2^w) t x % 2^W := by
  induction t with
  | zero => simp only [jump, jumpApply, clip_eq]
  | succ t ih =>
    rw [jump, ih, clip_eq, jumpApply]
    generalize jumpApply (2^w) t x = a
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod a ((a % 2^W) <<< (w*2^t)) (2^W),
      Nat.mod_two_pow_shiftLeft_mod_two_pow, Nat.add_mod_mod, Nat.shiftLeft_eq, pow_mul]

theorem jump_eq_jumpMod (W p q x : ℕ) :
    jump W (p*2) (padicValNat 2 (q+1)+1) x = jumpMod (2^p) (2^W) q x := by
  rw [jump_eq, jumpMod, pow_mul]

def updateBits (p W : ℕ) : ℕ → ℕ → List Entry → List Entry
  | _,_,[] => []
  | r,q,e::es =>
    let tail := if q%2=0 then es else updateBits p W (r+1) (q/2) es
    let pre := clip W (e.fixedFactor*e.word)
    let word := if q%2=0 then pre else
      clip W (jump W ((p*2^(r+1))*2) (padicValNat 2 (q/2+1)+1) pre +
        (tail.headD (defaultEntry (1 <<< W))).word)
    ⟨word,e.fixedFactor⟩::tail

theorem updateBits_eq (p W r q : ℕ) (es : List Entry) :
    updateBits p W r q es = update (2^p) (2^W) r q es := by
  induction es generalizing r q with
  | nil => rfl
  | cons e es ih =>
    by_cases he : q%2=0
    · simp only [updateBits, update, he, ite_true, clip_eq]
    · simp only [updateBits, update, he, ite_false, ih, clip_eq, jump_eq_jumpMod,
        Nat.shiftLeft_eq, Nat.one_mul, pow_mul]

def step (p W m : ℕ) (s : Stream) : Stream :=
  let es := updateBits p W 0 m s.cache
  ⟨clip W (jump W (p*2) (padicValNat 2 (m+1)+1) s.root +
    (es.headD (defaultEntry (1 <<< W))).word),es⟩

theorem step_eq (p W m : ℕ) (s : Stream) :
    step p W m s = s.step (2^p) (2^W) m := by
  simp only [step, Stream.step, updateBits_eq, jump_eq_jumpMod, clip_eq,
    Nat.shiftLeft_eq, Nat.one_mul]

def advanceBits (p W : ℕ) : ℕ → ℕ → Stream → Stream
  | 0,_,s => s
  | n+1,m,s => advanceBits p W n (m+1) (step p W m s)

theorem advanceBits_eq (p W n m : ℕ) (s : Stream) :
    advanceBits p W n m s = advance (2^p) (2^W) n m s := by
  induction n generalizing m s with
  | zero => rfl
  | succ n ih => simp only [advanceBits, advance, step_eq, ih]

def replayBits (p N : ℕ) : ℕ → ℕ → Stream → Stream → Bool
  | 0,_,_,_ => true
  | n+1,m,ms,vs =>
    let ms' := ms.step 1 0 m
    let vs' := step p (p*N) m vs
    (if 3≤m+1 then check (m+1) p N ms'.root vs'.root else true) &&
      replayBits p N n (m+1) ms' vs'

theorem replayBits_eq (p N n m : ℕ) (ms vs : Stream) :
    replayBits p N n m ms vs = replayExact (2^p) N n m ms vs := by
  induction n generalizing m ms vs with
  | zero => rfl
  | succ n ih => simp only [replayBits, replayExact, check_eq, step_eq, ih, pow_mul]

def rangeBits (lo hi p N d : ℕ) : Bool :=
  let ms := advance 1 0 lo 0 (Stream.start 1 0 d)
  let vs := advanceBits p (p*N) lo 0 (Stream.start (1 <<< p) (1 <<< (p*N)) d)
  replayBits p N (hi-lo) lo ms vs

theorem rangeBits_eq (lo hi p N d : ℕ) :
    rangeBits lo hi p N d = rangeCertificate lo hi p N d := by
  rw [rangeCertificate_eq_exact]
  simp only [rangeBits, rangeCertificateExact, replayBits_eq, advanceBits_eq,
    Nat.shiftLeft_eq, Nat.one_mul, pow_mul]

end Swarm.BBFM7.LazyCarry.BitReplay
