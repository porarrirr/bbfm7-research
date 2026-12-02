import Swarm.Contributions.BBFM7LazyCarryReplay

namespace Swarm.BBFM7.LazyCarry

deriving instance DecidableEq for Entry
deriving instance DecidableEq for Stream

/-- Compose checked adjacent portions of the original replay, without
    executing the combined Boolean expression in one kernel reduction. -/
theorem appendAccepted (b N n t m : ℕ) (ms vs : Stream)
    (ha : replay b N n m ms vs = true)
    (hb : replay b N t (m+n) (advance 1 0 n m ms)
      (advance b (b^N) n m vs) = true) :
    replay b N (n+t) m ms vs = true := by
  induction n generalizing m ms vs with
  | zero => simpa only [Nat.zero_add, Nat.add_zero, advance] using hb
  | succ n ih =>
    let ms' := ms.step 1 0 m
    let vs' := vs.step b (b^N) m
    let ok := if 3≤m+1 then fastCheck (m+1) b N ms'.root vs'.root else true
    have ha' : (ok && replay b N n (m+1) ms' vs') = true := ha
    have hp := Bool.and_eq_true_iff.mp ha'
    have hb' : replay b N t (m+1+n) (advance 1 0 n (m+1) ms')
        (advance b (b^N) n (m+1) vs') = true := by
      rw [show m+1+n=m+(n+1) by omega]
      exact hb
    have ht := ih (m+1) ms' vs' hp.2 hb'
    rw [show n+1+t=(n+t)+1 by omega]
    change (ok && replay b N (n+t) (m+1) ms' vs') = true
    exact Bool.and_eq_true_iff.mpr ⟨hp.1,ht⟩

namespace CompactPilot

def radix : ℕ := 2^512
def modulus : ℕ := radix^1026

/-- A compressed word is untrusted data. It acquires no semantic meaning
    until the closed equality of complete restored stream states is checked. -/
structure Word where
  width : ℕ
  height : ℕ
  value : ℕ

/-- Repack binary groups of digits by a balanced tree. The destination
    digit stride can be larger than the source stride. -/
def repack (src dst : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % 2^src
  | t+1, x =>
    if x=0 then 0 else
      let h := 2^t
      let lo := repack src dst t (x % 2^(src*h))
      let hi := repack src dst t (x >>> (src*h))
      lo + (hi <<< (dst*h))

def unpack (w : Word) (stride : ℕ) : ℕ :=
  repack w.width (512*stride) w.height w.value

/-- Reconstruct all fields of the literal lazy state, including each
    cached fixed factor, from smaller unweighted child source words. -/
def restoreEntries (m : ℕ) : ℕ → List Word → List Entry
  | _, [] => []
  | r, w::ws =>
    let f := factor r radix % modulus
    ⟨(f^(m/2^r) * unpack w (2^(r+1)))%modulus, f⟩ ::
      restoreEntries m (r+1) ws

def restore (m : ℕ) (root : Word) (children : List Word) : Stream :=
  ⟨unpack root 1 % modulus, restoreEntries m 0 children⟩

def value0 : Stream := Stream.start radix modulus 8
def mass (m : ℕ) : Stream := advance 1 0 m 0 (Stream.start 1 0 8)

/-- Tail-recursive fused replay execution. One kernel evaluation advances
    the exact mass stream, advances the modular value stream, and evaluates
    the same guard Boolean as `replay`, avoiding three recomputations without
    retaining every intermediate stream on the recursion stack. -/
def replayRunAux (b N : ℕ) :
    ℕ → ℕ → Stream → Stream → Bool → Stream × Stream × Bool
  | 0, _, ms, vs, accepted => (ms, vs, accepted)
  | n+1, m, ms, vs, accepted =>
    let ms' := ms.step 1 0 m
    let vs' := vs.step b (b^N) m
    let ok := if 3≤m+1 then fastCheck (m+1) b N ms'.root vs'.root else true
    replayRunAux b N n (m+1) ms' vs' (accepted && ok)

def replayRun (b N n m : ℕ) (ms vs : Stream) : Stream × Stream × Bool :=
  replayRunAux b N n m ms vs true

theorem replayRunAux_ms (b N n m : ℕ) (ms vs : Stream) (accepted : Bool) :
    (replayRunAux b N n m ms vs accepted).1 = advance 1 0 n m ms := by
  induction n generalizing m ms vs accepted with
  | zero => rfl
  | succ n ih => simp [replayRunAux, advance, ih]

theorem replayRunAux_vs (b N n m : ℕ) (ms vs : Stream) (accepted : Bool) :
    (replayRunAux b N n m ms vs accepted).2.1 = advance b (b^N) n m vs := by
  induction n generalizing m ms vs accepted with
  | zero => rfl
  | succ n ih => simp [replayRunAux, advance, ih]

theorem replayRunAux_bool (b N n m : ℕ) (ms vs : Stream) (accepted : Bool) :
    (replayRunAux b N n m ms vs accepted).2.2 =
      (accepted && replay b N n m ms vs) := by
  induction n generalizing m ms vs accepted with
  | zero => simp [replayRunAux, replay]
  | succ n ih => simp [replayRunAux, replay, ih, Bool.and_assoc]

theorem replayRun_ms (b N n m : ℕ) (ms vs : Stream) :
    (replayRun b N n m ms vs).1 = advance 1 0 n m ms :=
  replayRunAux_ms b N n m ms vs true

theorem replayRun_vs (b N n m : ℕ) (ms vs : Stream) :
    (replayRun b N n m ms vs).2.1 = advance b (b^N) n m vs :=
  replayRunAux_vs b N n m ms vs true

theorem replayRun_bool (b N n m : ℕ) (ms vs : Stream) :
    (replayRun b N n m ms vs).2.2 = replay b N n m ms vs := by
  rw [replayRun, replayRunAux_bool]
  simp

end CompactPilot
end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.appendAccepted
