import Swarm.Contributions.BBFM7LazyCarryReplay

namespace Swarm.BBFM7.LazyCarry

/-- Composition of the exact state transitions, with no evaluated checkpoint
assumed. -/
theorem advance_append_checked (b C n t m : ℕ) (s : Stream) :
    advance b C (n+t) m s =
      advance b C t (m+n) (advance b C n m s) := by
  induction n generalizing m s with
  | zero => simp [advance]
  | succ n ih =>
    rw [show n+1+t=n+t+1 by omega]
    change advance b C (n+t) (m+1) (s.step b C m) =
      advance b C t (m+(n+1)) (advance b C n (m+1) (s.step b C m))
    rw [ih, show m+1+n=m+(n+1) by omega]

/-- Splitting the Boolean replay preserves its literal state and every
individual row test, including the two-digit boundary halos. -/
theorem replay_append_checked (b N n t m : ℕ) (ms vs : Stream) :
    replay b N (n+t) m ms vs =
      (replay b N n m ms vs &&
        replay b N t (m+n) (advance 1 0 n m ms)
          (advance b (b^N) n m vs)) := by
  induction n generalizing m ms vs with
  | zero => simp [replay, advance]
  | succ n ih =>
    rw [show n+1+t=n+t+1 by omega]
    simp only [replay, advance]
    rw [ih, show m+1+n=m+(n+1) by omega]
    cases (if 3≤m+1 then fastCheck (m+1) b N
      (ms.step 1 0 m).root (vs.step b (b^N) m).root else true) <;> rfl

/-- Join two adjacent literal checks. Both are run at identical radix,
modulus and cache depth. The conclusion is exactly the original Boolean. -/
theorem join_range_checked (lo mid hi p N d : ℕ)
    (hl : lo≤mid) (hh : mid≤hi)
    (hleft : rangeCertificate lo mid p N d=true)
    (hright : rangeCertificate mid hi p N d=true) :
    rangeCertificate lo hi p N d=true := by
  have hidx : lo+(mid-lo)=mid := Nat.add_sub_of_le hl
  have hm : advance 1 0 (mid-lo) lo
      (advance 1 0 lo 0 (Stream.start 1 0 d)) =
        advance 1 0 mid 0 (Stream.start 1 0 d) := by
    simpa only [Nat.zero_add, hidx] using
      (advance_append_checked 1 0 lo (mid-lo) 0 (Stream.start 1 0 d)).symm
  have hv : advance (2^p) ((2^p)^N) (mid-lo) lo
      (advance (2^p) ((2^p)^N) lo 0 (Stream.start (2^p) ((2^p)^N) d)) =
        advance (2^p) ((2^p)^N) mid 0 (Stream.start (2^p) ((2^p)^N) d) := by
    simpa only [Nat.zero_add, hidx] using
      (advance_append_checked (2^p) ((2^p)^N) lo (mid-lo) 0
        (Stream.start (2^p) ((2^p)^N) d)).symm
  unfold rangeCertificate at hleft hright ⊢
  rw [show hi-lo=(mid-lo)+(hi-mid) by omega, replay_append_checked]
  rw [hidx, hm, hv, hleft, hright]
  rfl

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.join_range_checked
