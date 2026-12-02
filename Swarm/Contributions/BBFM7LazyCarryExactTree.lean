import Swarm.Contributions.BBFM7LazyCarryReplay

namespace Swarm.BBFM7.LazyCarry

/-! The directed 48-bit guard is sound but creates many kernel reductions
per coefficient. Use the equivalent exact integer product test instead.
The radix, two-digit halos, mass guard, recurrence and source endpoint
are unchanged. -/

def exactTriple (a b c : ℕ) : Bool :=
  decide (a*c≤b^2)

theorem triple_eq_exact (a b c : ℕ) :
    WholewordFinite.triple a b c=exactTriple a b c := by
  cases hq : WholewordFinite.quickCheck a b c with
  | false => simp [WholewordFinite.triple,hq,exactTriple]
  | true =>
    have h := WholewordFinite.quickCheck_sound a b c hq
    simp [WholewordFinite.triple,hq,exactTriple,h]

def exactTree (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,n,x =>
    if n=0 then true else exactTriple (WholewordFinite.digit b x 0)
      (WholewordFinite.digit b x 1) (WholewordFinite.digit b x 2)
  | t+1,n,x =>
    if n=0 then true else
      let h := 2^t
      exactTree b t (min n h) (x%b^(h+2)) &&
        exactTree b t (n-h) (x/b^h)

theorem checkTree_eq_exact (b t n x : ℕ) :
    WholewordFinite.checkTree b t n x=exactTree b t n x := by
  induction t generalizing n x with
  | zero => simp only [WholewordFinite.checkTree,exactTree,triple_eq_exact]
  | succ t ih => simp only [WholewordFinite.checkTree,exactTree,ih]

def fastCheckExact (m b N mass x : ℕ) : Bool :=
  let c := centerFast 14 (2*m)
  let t := c.log2+1
  decide (2*m<2^14 ∧ c+2≤N) &&
    (decide (mass<b ∧ c≤2^t) &&
      exactTree b t c (x%b^(c+2)))

theorem fastCheck_eq_exact (m b N mass x : ℕ) :
    fastCheck m b N mass x=fastCheckExact m b N mass x := by
  simp only [fastCheck,fastCheckExact,checkTree_eq_exact]

def replayExact (b N : ℕ) : ℕ → ℕ → Stream → Stream → Bool
  | 0,_,_,_ => true
  | n+1,m,ms,vs =>
    let ms' := ms.step 1 0 m
    let vs' := vs.step b (b^N) m
    (if 3≤m+1 then fastCheckExact (m+1) b N ms'.root vs'.root else true) &&
      replayExact b N n (m+1) ms' vs'

theorem replay_eq_exact (b N n m : ℕ) (ms vs : Stream) :
    replay b N n m ms vs=replayExact b N n m ms vs := by
  induction n generalizing m ms vs with
  | zero => rfl
  | succ n ih => simp only [replay,replayExact,fastCheck_eq_exact,ih]

def rangeCertificateExact (lo hi p N d : ℕ) : Bool :=
  let b := 2^p
  let C := b^N
  let ms := advance 1 0 lo 0 (Stream.start 1 0 d)
  let vs := advance b C lo 0 (Stream.start b C d)
  replayExact b N (hi-lo) lo ms vs

theorem rangeCertificate_eq_exact (lo hi p N d : ℕ) :
    rangeCertificate lo hi p N d=rangeCertificateExact lo hi p N d := by
  simp only [rangeCertificate,rangeCertificateExact,replay_eq_exact]

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.rangeCertificate_eq_exact
