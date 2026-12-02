import Swarm.Contributions.BBFM7FiniteLinearReplay

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.BBFM7.FiniteLinearGuard
open Swarm.BBFM7.ModularFiniteStream (Rep init init_rep nextWords next_rep next_length)

/-- Independently compute a checkpoint by the exact, source-linked modular
recurrence. It is not an external checkpoint or a hash of one. -/
def advance (p c : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0,_,xs => xs
  | n+1,m,xs => advance p c n (m+1) (nextWords p c m 0 xs)

theorem advance_length (p c n m : ℕ) (xs : List ℕ) :
    (advance p c n m xs).length=xs.length := by
  induction n generalizing m xs with
  | zero => rfl
  | succ n ih => rw [advance,ih,next_length]

theorem advance_rep (p c n m : ℕ) (xs : List ℕ)
    (h : Rep m p c 0 xs) (hcap : m+n<2^(xs.length-1)) :
    Rep (m+n) p c 0 (advance p c n m xs) := by
  induction n generalizing m xs with
  | zero => simpa [advance] using h
  | succ n ih =>
    have hn : Rep (m+1) p c 0 (nextWords p c m 0 xs) :=
      next_rep m p c 0 xs h (by simp; omega)
    have hc : m+1+n<2^((nextWords p c m 0 xs).length-1) := by
      rw [next_length]
      omega
    rw [advance,show m+(n+1)=m+1+n by omega]
    exact ih (m+1) (nextWords p c m 0 xs) hn hc

/-- This closed range test can have its own radix, truncation and
capacity. All earlier rows are generated, but only the requested rows
undergo the guard/LC check. -/
def rangeCertificate (lo hi p N d : ℕ) : Bool :=
  let c := (2^p)^N
  let ms := advance 0 0 lo 0 (init d 0)
  let vs := advance p c lo 0 (init d c)
  replay p N (hi-lo) lo ms vs

theorem rangeCertificate_sound (lo hi p N d : ℕ)
    (hd : 1≤d) (hcap : hi<2^(d-1)) (h : rangeCertificate lo hi p N d=true)
    (m k : ℕ) (hm : 3≤m) (hlo : lo<m) (hhi : m≤hi) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  let c := (2^p)^N
  let ms := advance 0 0 lo 0 (init d 0)
  let vs := advance p c lo 0 (init d c)
  have hclo : lo<2^(d-1) := by omega
  have hmrep : Rep lo 0 0 0 ms := by
    simpa only [Nat.zero_add] using
      advance_rep 0 0 lo 0 (init d 0) (init_rep d 0 0 0)
        (by simpa [init] using hclo)
  have hvrep : Rep lo p c 0 vs := by
    simpa only [Nat.zero_add] using
      advance_rep p c lo 0 (init d c) (init_rep d p c 0)
        (by simpa [init] using hclo)
  have hml : ms.length=d := by simp [ms,advance_length,init]
  have hvl : vs.length=d := by simp [vs,advance_length,init]
  have he : lo+(hi-lo)=hi := Nat.add_sub_of_le (by omega)
  change replay p N (hi-lo) lo ms vs=true at h
  exact replay_sound p N (hi-lo) lo ms vs hmrep hvrep
    (by rwa [hml]) (by rwa [hvl])
    (by rwa [hml,he]) (by rwa [hvl,he]) h m k hm hlo (by rwa [he]) hk

end Swarm.BBFM7.FiniteLinearGuard

#print axioms Swarm.BBFM7.FiniteLinearGuard.advance_rep
#print axioms Swarm.BBFM7.FiniteLinearGuard.rangeCertificate_sound
