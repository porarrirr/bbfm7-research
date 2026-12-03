import Swarm.Contributions.BBFM7LazyCarryCutReplay

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

open Swarm.BBFM7Structural (CoefficientLC)

structure State where
  mass : Stream
  value : Stream

/-- Use the same symbolic radix and modulus at all checkpoint boundaries. -/
def radix (p : ℕ) : ℕ := 2^p
def modulus (p N : ℕ) : ℕ := (radix p)^N

def State.Rep (p N m d : ℕ) (s : State) : Prop :=
  s.mass.Rep 1 0 m ∧ s.value.Rep (radix p) (modulus p N) m ∧
    s.mass.cache.length = d ∧ s.value.cache.length = d

def start (p N d : ℕ) : State :=
  ⟨Stream.start 1 0 d, Stream.start (1 <<< p) (1 <<< (p*N)) d⟩

theorem start_rep (p N d : ℕ) : (start p N d).Rep p N 0 d := by
  unfold start State.Rep
  simp only [Nat.shiftLeft_eq, Nat.one_mul, pow_mul]
  exact ⟨Stream.start_rep 1 0 d, Stream.start_rep (radix p) (modulus p N) d,
    initial_length 1 0 d 0, initial_length (radix p) (modulus p N) d 0⟩

def next (p N n m : ℕ) (s : State) : State :=
  ⟨advance 1 0 n m s.mass, advanceBits p (p*N) n m s.value⟩

theorem next_rep {p N n m d : ℕ} {s : State}
    (hs : s.Rep p N m d) (hcap : m+n < 2^d) :
    (next p N n m s).Rep p N (m+n) d := by
  obtain ⟨hm, hv, hml, hvl⟩ := hs
  unfold next State.Rep
  simp only [advanceBits_eq, pow_mul]
  exact ⟨advance_rep 1 0 n m s.mass hm (by rwa [hml]),
    advance_rep (radix p) (modulus p N) n m s.value hv (by rwa [hvl]),
    (advance_length 1 0 n m s.mass).trans hml,
    (advance_length (radix p) (modulus p N) n m s.value).trans hvl⟩

/-- Raise a word to a power of two, clipping after each squaring. -/
def squareClip (W : ℕ) : ℕ → ℕ → ℕ
  | 0, x => clip W x
  | n+1, x =>
    let y := squareClip W n x
    clip W (y*y)

theorem squareClip_eq (W n x : ℕ) : squareClip W n x = x^(2^n) % 2^W := by
  induction n with
  | zero => simp [squareClip, clip_eq]
  | succ n ih =>
    simp only [squareClip, ih, clip_eq, ← Nat.mul_mod, pow_succ (2 : ℕ), pow_mul, pow_two]

/-- Fixed factors reconstructed by bounded operations and shared by every
checkpoint at the same radix and modulus. -/
def factorBits (W p : ℕ) : ℕ → ℕ
  | 0 => squareClip W 1 (1 + (1 <<< p))
  | r+1 => clip W (squareClip W (r+2) (1 + (1 <<< p)) * factorBits W (p*2) r)

theorem factorBits_eq (W p r : ℕ) : factorBits W p r = factor r (2^p) % 2^W := by
  induction r generalizing p with
  | zero => simp [factorBits, squareClip_eq, Nat.shiftLeft_eq, factor]
  | succ r ih =>
    simp only [factorBits, squareClip_eq, Nat.shiftLeft_eq, Nat.one_mul, ih, clip_eq,
      ← Nat.mul_mod, factor, pow_mul]

/-- Bounded modular powering with least-significant exponent bits first. -/
def powerClip (W x : ℕ) : List Bool → ℕ
  | [] => clip W 1
  | bit :: bits =>
    let y := powerClip W x bits
    let even := clip W (y*y)
    if bit then clip W (x*even) else even

def exponent : List Bool → ℕ
  | [] => 0
  | bit :: bits => 2 * exponent bits + bit.toNat

theorem powerClip_eq (W x : ℕ) (bits : List Bool) :
    powerClip W x bits = x^(exponent bits) % 2^W := by
  induction bits with
  | nil => simp [powerClip, exponent, clip_eq]
  | cons bit bits ih =>
    have he : clip W (powerClip W x bits * powerClip W x bits) =
        x^(2 * exponent bits) % 2^W := by
      rw [ih, clip_eq, ← Nat.mul_mod, mul_comm 2, pow_mul, pow_two]
    cases bit
    · simp [powerClip, exponent, he]
    · simp only [powerClip, ite_true, exponent, Bool.toNat_true, he, clip_eq, pow_succ]
      rw [Nat.mul_mod_mod, mul_comm x]

/-- Join two disjoint groups of bits, with the high group starting at bit `w`. -/
def joinWords (w lo hi : ℕ) : ℕ := lo + (hi <<< w)

/-- Decode a small-radix word by moving its digits into wider slots.
The decoded state is always checked by full equality before use. -/
def spreadWord (src dst : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x =>
    if x = 0 then 0 else
      let count := 2^h
      joinWords (dst*count)
        (spreadWord src dst h (clip (src*count) x))
        (spreadWord src dst h (x >>> (src*count)))

/-- Check equality of the root and every word and fixed factor in the cache. -/
def sameCache : List Entry → List Entry → Bool
  | e :: es, f :: fs => (e.word == f.word) && (e.fixedFactor == f.fixedFactor) && sameCache es fs
  | [], [] => true
  | _, _ => false

theorem sameCache_sound {es fs : List Entry} (h : sameCache es fs = true) : es = fs := by
  induction es generalizing fs with
  | nil => cases fs <;> simp_all [sameCache]
  | cons e es ih =>
    cases fs with
    | nil => simp [sameCache] at h
    | cons f fs =>
      simp only [sameCache, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hw, hf⟩, ht⟩ := h
      have he : e = f := by cases e; cases f; simp_all
      rw [he, ih ht]

def sameStream (s t : Stream) : Bool :=
  (s.root == t.root) && sameCache s.cache t.cache

theorem sameStream_sound {s t : Stream} (h : sameStream s t = true) : s = t := by
  obtain ⟨hr, hc⟩ := Bool.and_eq_true_iff.mp h
  have he := sameCache_sound hc
  have hw := eq_of_beq hr
  cases s
  cases t
  simp_all

def sameState (s t : State) : Bool := sameStream s.mass t.mass && sameStream s.value t.value

theorem sameState_sound {s t : State} (h : sameState s t = true) : s = t := by
  obtain ⟨hm, hv⟩ := Bool.and_eq_true_iff.mp h
  have hme := sameStream_sound hm
  have hve := sameStream_sound hv
  cases s
  cases t
  simp_all

theorem sameState_complete (s : State) : sameState s s = true := by
  have sameCache_self (es : List Entry) : sameCache es es = true := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [sameCache, ih]
  simp [sameState, sameStream, sameCache_self]

theorem checkpoint_rep {p N n m d : ℕ} {s t : State}
    (hs : s.Rep p N m d) (hcap : m+n < 2^d)
    (h : sameState (next p N n m s) t = true) : t.Rep p N (m+n) d :=
  sameState_sound h ▸ next_rep hs hcap

theorem block_sound {cutoff : ℕ → ℕ} {p N n m d : ℕ} {s : State}
    (hs : s.Rep p N m d) (hcap : m+n < 2^d)
    (h : replayBelow cutoff p N n m s.mass s.value = true)
    (j k : ℕ) (hlo : m < j) (hhi : j ≤ m+n) (hk : 1 ≤ k) (hcut : k < cutoff j) :
    CoefficientLC (numB (2*j)) k := by
  obtain ⟨hm, hv, hml, hvl⟩ := hs
  exact replayBelow_sound cutoff p N n m s.mass s.value hm hv (by rwa [hml])
    (by rwa [hvl]) h j k hlo hhi hk hcut

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
