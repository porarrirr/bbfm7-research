import Swarm.Contributions.BBFM7LazyCarryCutResume

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

open Swarm.BBFM7Structural (CoefficientLC)

/-- Pattern matching on a closed word forces its value before calling the continuation. -/
def withWord {α : Type} (word : ℕ) (f : ℕ → α) : α :=
  match word with
  | 0 => f 0
  | n+1 => f (n+1)

theorem withWord_eq {α : Type} (word : ℕ) (f : ℕ → α) :
    withWord word f = f word := by cases word <;> rfl

def withCache {α : Type} (entries : List Entry) (f : List Entry → α) : α :=
  match entries with
  | [] => f []
  | e :: es => withWord e.word fun word =>
    withWord e.fixedFactor fun factor =>
      withCache es fun rest => f (⟨word, factor⟩ :: rest)

theorem withCache_eq {α : Type} (entries : List Entry) (f : List Entry → α) :
    withCache entries f = f entries := by
  induction entries generalizing f with
  | nil => rfl
  | cons e es ih => cases e; simp [withCache, withWord_eq, ih]

def withStream {α : Type} (s : Stream) (f : Stream → α) : α :=
  withWord s.root fun root =>
    withCache s.cache fun cache => f ⟨root, cache⟩

theorem withStream_eq {α : Type} (s : Stream) (f : Stream → α) :
    withStream s f = f s := by
  cases s
  simp [withStream, withWord_eq, withCache_eq]

def advanceStrict (step : ℕ → Stream → Stream) : ℕ → ℕ → Stream → Stream
  | 0, _, s => s
  | n+1, m, s => withStream (step m s) fun t => advanceStrict step n (m+1) t

theorem advanceStrict_mass (n m : ℕ) (s : Stream) :
    advanceStrict (fun j t => t.step 1 0 j) n m s = advance 1 0 n m s := by
  induction n generalizing m s with
  | zero => rfl
  | succ n ih => simp only [advanceStrict, withStream_eq, advance, ih]

theorem advanceStrict_value (p W n m : ℕ) (s : Stream) :
    advanceStrict (step p W) n m s = advanceBits p W n m s := by
  induction n generalizing m s with
  | zero => rfl
  | succ n ih => simp only [advanceStrict, withStream_eq, advanceBits, ih]

def nextStrict (p N n m : ℕ) (s : State) : State :=
  ⟨withStream s.mass (advanceStrict (fun j t => t.step 1 0 j) n m),
    withStream s.value (advanceStrict (step p (p*N)) n m)⟩

theorem nextStrict_eq (p N n m : ℕ) (s : State) :
    nextStrict p N n m s = next p N n m s := by
  simp only [nextStrict, withStream_eq, advanceStrict_mass, advanceStrict_value, next]

theorem strict_checkpoint_rep {p N n m d : ℕ} {s t : State}
    (hs : s.Rep p N m d) (hcap : m+n < 2^d)
    (h : sameState (nextStrict p N n m s) t = true) : t.Rep p N (m+n) d :=
  checkpoint_rep hs hcap (by rwa [nextStrict_eq] at h)

def replayStrict (cutoff : ℕ → ℕ) (p N : ℕ) : ℕ → ℕ → Stream → Stream → Bool
  | 0, _, _, _ => true
  | n+1, m, ms, vs =>
    withStream (ms.step 1 0 m) fun ms' =>
    withStream (step p (p*N) m vs) fun vs' =>
      checkBelow p N (cutoff (m+1)) ms'.root vs'.root &&
        replayStrict cutoff p N n (m+1) ms' vs'

theorem replayStrict_eq (cutoff : ℕ → ℕ) (p N n m : ℕ) (ms vs : Stream) :
    replayStrict cutoff p N n m ms vs = replayBelow cutoff p N n m ms vs := by
  induction n generalizing m ms vs with
  | zero => rfl
  | succ n ih => simp only [replayStrict, withStream_eq, replayBelow, ih]

def checkStrict (cutoff : ℕ → ℕ) (p N n m : ℕ) (s : State) : Bool :=
  withStream s.mass fun ms =>
  withStream s.value fun vs =>
    replayStrict cutoff p N n m ms vs

theorem strict_block_sound {cutoff : ℕ → ℕ} {p N n m d : ℕ} {s : State}
    (hs : s.Rep p N m d) (hcap : m+n < 2^d)
    (h : checkStrict cutoff p N n m s = true)
    (j k : ℕ) (hlo : m < j) (hhi : j ≤ m+n) (hk : 1 ≤ k) (hcut : k < cutoff j) :
    CoefficientLC (numB (2*j)) k := by
  simp only [checkStrict, withStream_eq, replayStrict_eq] at h
  exact block_sound hs hcap h j k hlo hhi hk hcut

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
