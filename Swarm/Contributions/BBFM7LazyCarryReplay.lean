import Swarm.Contributions.BBFM7LazyCarry
import Swarm.Contributions.BBFM7WholewordFinite

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.BBFM7.LazyCarry

/-- Binary center evaluation, avoiding a sum over every n. -/
def centerFast : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,n => n/2+2*centerFast d (n/2)

theorem centerFast_eq (d n : ℕ) (h : n<2^d) :
    centerFast d n=center n := by
  induction d generalizing n with
  | zero =>
    have hn : n=0 := by simp at h; omega
    subst n
    simp [centerFast,center]
  | succ d ih =>
    have hh : n/2<2^d := by rw [pow_succ] at h; omega
    rw [centerFast,ih _ hh]
    by_cases he : n%2=0
    · conv_rhs => rw [show n=2*(n/2) by omega,center_double]
    · conv_rhs => rw [show n=2*(n/2)+1 by omega,center_odd,center_double]

/-- Only the lower-half coefficient digits are examined. Mass and
support length are checked against the actual source. -/
def fastCheck (m b N mass x : ℕ) : Bool :=
  let c := centerFast 14 (2*m)
  let t := c.log2+1
  decide (2*m<2^14 ∧ c+2≤N) &&
    (decide (mass<b ∧ c≤2^t) &&
      WholewordFinite.checkTree b t c (x%b^(c+2)))

theorem fastCheck_sound (m b N : ℕ) (hm : 3≤m)
    (h : fastCheck m b N (packedEven m 1) (packedEven m b%b^N)=true)
    (k : ℕ) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  let c := centerFast 14 (2*m)
  let t := c.log2+1
  change (decide (2*m<2^14 ∧ c+2≤N) &&
    (decide (packedEven m 1<b ∧ c≤2^t) &&
      WholewordFinite.checkTree b t c (packedEven m b%b^N%b^(c+2))))=true at h
  have hp := Bool.and_eq_true_iff.mp h
  obtain ⟨hn,hN⟩ := (of_decide_eq_true hp.1 : 2*m<2^14 ∧ c+2≤N)
  have hc : c=center (2*m) := centerFast_eq _ _ hn
  have hr := hp.2
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow b hN)] at hr
  have hrow : WholewordFinite.rowCheck m b (packedEven m 1) (packedEven m b)=true := by
    unfold WholewordFinite.rowCheck
    rw [← hc]
    exact hr
  exact WholewordFinite.rowCheck_sound m b hm hrow k hk

def advance (b C : ℕ) : ℕ → ℕ → Stream → Stream
  | 0,_,s => s
  | n+1,m,s => advance b C n (m+1) (s.step b C m)

theorem advance_length (b C n m : ℕ) (s : Stream) :
    (advance b C n m s).cache.length=s.cache.length := by
  induction n generalizing m s with
  | zero => rfl
  | succ n ih => rw [advance,ih,Stream.step_length]

theorem advance_rep (b C n m : ℕ) (s : Stream)
    (h : s.Rep b C m) (hcap : m+n<2^s.cache.length) :
    (advance b C n m s).Rep b C (m+n) := by
  induction n generalizing m s with
  | zero => simpa [advance] using h
  | succ n ih =>
    have hn := s.step_rep b C m h (by omega)
    have hc : m+1+n<2^(s.step b C m).cache.length := by
      rw [Stream.step_length]
      omega
    rw [advance,show m+(n+1)=m+1+n by omega]
    exact ih (m+1) (s.step b C m) hn hc

/-- Separate exact mass and modular value streams. All high-layer
updates occur only at actual binary carries. -/
def replay (b N : ℕ) : ℕ → ℕ → Stream → Stream → Bool
  | 0,_,_,_ => true
  | n+1,m,ms,vs =>
    let ms' := ms.step 1 0 m
    let vs' := vs.step b (b^N) m
    (if 3≤m+1 then fastCheck (m+1) b N ms'.root vs'.root else true) &&
      replay b N n (m+1) ms' vs'

theorem replay_sound (b N n m : ℕ) (ms vs : Stream)
    (hm : ms.Rep 1 0 m) (hv : vs.Rep b (b^N) m)
    (hmc : m+n<2^ms.cache.length) (hvc : m+n<2^vs.cache.length)
    (h : replay b N n m ms vs=true)
    (j k : ℕ) (hj : 3≤j) (hlo : m<j) (hhi : j≤m+n) (hk : 1≤k) :
    (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1)≤
      ((numB (2*j)).coeff k)^2 := by
  induction n generalizing m ms vs with
  | zero => omega
  | succ n ih =>
    let ms' := ms.step 1 0 m
    let vs' := vs.step b (b^N) m
    have hm' : ms'.Rep 1 0 (m+1) := ms.step_rep 1 0 m hm (by omega)
    have hv' : vs'.Rep b (b^N) (m+1) := vs.step_rep b (b^N) m hv (by omega)
    have hmc' : m+1+n<2^ms'.cache.length := by
      change m+1+n<2^(ms.step 1 0 m).cache.length
      rw [Stream.step_length]
      omega
    have hvc' : m+1+n<2^vs'.cache.length := by
      change m+1+n<2^(vs.step b (b^N) m).cache.length
      rw [Stream.step_length]
      omega
    change ((if 3≤m+1 then fastCheck (m+1) b N ms'.root vs'.root else true) &&
      replay b N n (m+1) ms' vs')=true at h
    have hp := Bool.and_eq_true_iff.mp h
    by_cases he : j=m+1
    · have h3 : 3≤m+1 := by omega
      have hr := hp.1
      rw [ite_eq_left h3,hm'.1,Nat.mod_zero,hv'.1] at hr
      rw [he]
      exact fastCheck_sound (m+1) b N h3 hr k hk
    · exact ih (m+1) ms' vs' hm' hv' hmc' hvc' hp.2 (by omega) (by omega)

def rangeCertificate (lo hi p N d : ℕ) : Bool :=
  let b := 2^p
  let C := b^N
  let ms := advance 1 0 lo 0 (Stream.start 1 0 d)
  let vs := advance b C lo 0 (Stream.start b C d)
  replay b N (hi-lo) lo ms vs

theorem rangeCertificate_sound (lo hi p N d : ℕ)
    (hcap : hi<2^d) (h : rangeCertificate lo hi p N d=true)
    (m k : ℕ) (hm : 3≤m) (hlo : lo<m) (hhi : m≤hi) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  let b := 2^p
  let C := b^N
  let ms := advance 1 0 lo 0 (Stream.start 1 0 d)
  let vs := advance b C lo 0 (Stream.start b C d)
  have hclo : lo<2^d := by omega
  have hmrep : ms.Rep 1 0 lo := by
    simpa only [Nat.zero_add] using advance_rep 1 0 lo 0 (Stream.start 1 0 d)
      (Stream.start_rep 1 0 d) (by simpa [Stream.start,initial_length] using hclo)
  have hvrep : vs.Rep b C lo := by
    simpa only [Nat.zero_add] using advance_rep b C lo 0 (Stream.start b C d)
      (Stream.start_rep b C d) (by simpa [Stream.start,initial_length] using hclo)
  have hml : ms.cache.length=d := by simp [ms,advance_length,Stream.start,initial_length]
  have hvl : vs.cache.length=d := by simp [vs,advance_length,Stream.start,initial_length]
  have he : lo+(hi-lo)=hi := Nat.add_sub_of_le (by omega)
  change replay b N (hi-lo) lo ms vs=true at h
  exact replay_sound b N (hi-lo) lo ms vs hmrep hvrep
    (by rwa [hml,he]) (by rwa [hvl,he]) h m k hm hlo (by rwa [he]) hk

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.fastCheck_sound
#print axioms Swarm.BBFM7.LazyCarry.rangeCertificate_sound
