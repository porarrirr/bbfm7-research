import Swarm.Contributions.BBFM7LazyExactPacked
import Mathlib.Tactic

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.BBFM7.LazyCarry
open Swarm.BBFM7.LazyExactPacked (jumpApply jumpApply_packed)

/-! Evaluate the literal layer at its *last parent request*. Every layer r
is called only at multiples of 2^r. Unlike the shift stream, all the
intervening mask applications are absorbed into a fixed batched factor. -/

def layerValue : ℕ → ℕ → ℕ → ℕ
  | 0,m,b => packedEven m b
  | r+1,m,b => (1+b)^(2*m)*layerValue r (m/2) (b^2)

def batched (r q b : ℕ) : ℕ := layerValue (r+1) (2^r*q) b

def factor : ℕ → ℕ → ℕ
  | 0,b => (1+b)^2
  | r+1,b => (1+b)^(2^(r+2))*factor r (b^2)

theorem layerValue_zero (r b : ℕ) : layerValue r 0 b=1 := by
  induction r generalizing b with
  | zero => simp [layerValue,packedEven]
  | succ r ih => simp [layerValue,ih]

theorem batched_zero (r b : ℕ) : batched r 0 b=1 := by
  simp [batched,layerValue_zero]

theorem batched_base (q b : ℕ) :
    batched 0 q b=(1+b)^(2*q)*packedEven (q/2) (b^2) := by
  simp [batched,layerValue]

theorem batched_succ (r q b : ℕ) :
    batched (r+1) q b=(1+b)^(2^(r+2)*q)*batched r q (b^2) := by
  unfold batched
  rw [layerValue]
  have hd : 2^(r+1)*q/2=2^r*q := by
    rw [pow_succ,show (2:ℕ)^r*2*q=(2^r*q)*2 by ring]
    exact Nat.mul_div_cancel _ (by decide)
  have hp : 2*(2^(r+1)*q)=2^(r+2)*q := by
    simp only [pow_succ]
    ring
  rw [hd,hp]

/-- The batched recurrence with no intervening child requests.
A child is advanced only at the odd old index q. -/
theorem batched_step (r q b : ℕ) :
    batched r (q+1) b =
      factor r b *
        (if q%2=0 then 1 else packedJump (q/2) (b^(2^(r+1)))) *
        batched r q b +
      (if q%2=0 then 0 else batched (r+1) ((q+1)/2) b) := by
  induction r generalizing q b with
  | zero =>
    have hp : 2*(q+1)=2*q+2 := by omega
    by_cases he : q%2=0
    · have hd : (q+1)/2=q/2 := by omega
      rw [batched_base,batched_base q,hd,hp,pow_add]
      simp only [he,ite_true,mul_one,add_zero,factor]
      ring
    · have hd : (q+1)/2=q/2+1 := by omega
      have hc : batched 1 ((q+1)/2) b =
          (1+b)^(2*(q+1))*((1+b^2)^(2*(q/2+1))*
            packedEven ((q/2+1)/2) ((b^2)^2)) := by
        have hpow : (2 : ℕ)^(0+2)*((q+1)/2)=2*(q+1) := by
          change 4*((q+1)/2)=2*(q+1)
          omega
        rw [batched_succ 0,hpow,batched_base,hd]
      have hrec : packedEven ((q+1)/2) (b^2) =
          packedJump (q/2) (b^2)*packedEven (q/2) (b^2) +
            (1+b^2)^(2*(q/2+1))*packedEven ((q/2+1)/2) ((b^2)^2) := by
        rw [hd,packedEven,show 2*(q/2)+2=2*(q/2+1) by omega]
      have hmul : (1+b)^(2*(q+1))=(1+b)^2*(1+b)^(2*q) := by
        rw [hp,pow_add]
        exact mul_comm _ _
      rw [batched_base (q+1),batched_base q]
      simp only [he,ite_false,factor]
      change (1+b)^(2*(q+1))*packedEven ((q+1)/2) (b^2) =
        (1+b)^2*packedJump (q/2) (b^2)*
          ((1+b)^(2*q)*packedEven (q/2) (b^2)) +
        batched 1 ((q+1)/2) b
      rw [hrec,hc,hmul]
      ring
  | succ r ih =>
    have hp : 2^(r+2)*(q+1)=2^(r+2)*q+2^(r+2) := by ring
    have hj : (b^2)^(2^(r+1))=b^(2^(r+2)) := by
      rw [← pow_mul]
      congr 1
      simp only [pow_succ]
      ring
    rw [batched_succ r (q+1) b,batched_succ r q b,ih q (b^2),hj]
    by_cases he : q%2=0
    · simp only [he,ite_true,mul_one,add_zero,factor,pow_add]
      ring
    · have hs : 2^(r+3)*((q+1)/2)=2^(r+2)*(q+1) := by
        rw [show r+3=(r+2)+1 by omega,pow_succ (2:ℕ) (r+2),mul_assoc,
          show 2*((q+1)/2)=q+1 by omega]
      rw [batched_succ (r+1) ((q+1)/2) b]
      simp only [he,ite_false,factor,hs]
      rw [hp,pow_add]
      ring

/-- Root receives precisely the new layer-zero batched value. -/
theorem root_step (m b : ℕ) :
    packedEven (m+1) b=packedJump m b*packedEven m b+batched 0 (m+1) b := by
  rw [packedEven,batched_base,show 2*(m+1)=2*m+2 by omega]

structure Entry where
  word : ℕ
  fixedFactor : ℕ

def defaultEntry (C : ℕ) : Entry := ⟨1%C,0⟩

/-- Modular squaring for a power-of-two exponent. Keeping every
intermediate value below `C` is essential for kernel replay. -/
def pow2Mod (a C : ℕ) : ℕ → ℕ
  | 0 => a%C
  | t+1 =>
    let x := pow2Mod a C t
    (x*x)%C

theorem pow2Mod_spec (a C t : ℕ) :
    pow2Mod a C t = a^(2^t)%C := by
  induction t with
  | zero => simp [pow2Mod]
  | succ t ih =>
    rw [pow2Mod, ih, ← Nat.mul_mod, ← pow_two, ← pow_mul]
    have he : (2:ℕ)^t*2 = 2^(t+1) := by rw [pow_succ]
    rw [he]

/-- A fused modular jump recurrence. The second component carries
`z^(2^t) % C`; once that factor vanishes modulo `C`, the remaining jump
iterations are identity steps and no further large multiplication is done. -/
def jumpApplyModAux (z C : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x%C,z%C)
  | t+1, x =>
    let p := jumpApplyModAux z C t x
    let a := if p.2=0 then p.1 else (p.1+p.1*p.2)%C
    let q := if p.2=0 then 0 else (p.2*p.2)%C
    (a,q)

theorem jumpApplyModAux_spec (z C t x : ℕ) :
    (jumpApplyModAux z C t x).1 = jumpApply z t x % C ∧
    (jumpApplyModAux z C t x).2 = z^(2^t)%C := by
  induction t generalizing x with
  | zero =>
    constructor
    · rfl
    · simp [jumpApplyModAux]
  | succ t ih =>
    rcases hp : jumpApplyModAux z C t x with ⟨a,p⟩
    have ihx := ih x
    rw [hp] at ihx
    obtain ⟨iha,ihp⟩ := ihx
    simp at iha ihp
    rw [jumpApplyModAux, hp]
    simp only
    rw [iha, ihp]
    constructor
    · by_cases hz : z^(2^t)%C = 0
      · simp [hz]
        rw [jumpApply]
        have hm : (jumpApply z t x * z^(2^t))%C = 0 := by
          rw [Nat.mul_mod, hz]
          simp
        rw [Nat.add_mod, hm]
        simp
      · simp [hz]
        rw [jumpApply]
        simp [Nat.add_mod, Nat.mul_mod]
    · by_cases hz : z^(2^t)%C = 0
      · simp [hz]
        symm
        have hexp : (2:ℕ)^(t+1)=2^t*2 := by rw [pow_succ]
        rw [hexp, pow_mul, pow_two, Nat.mul_mod, hz]
        simp
      · simp [hz]
        have hexp : (2:ℕ)^(t+1)=2^t*2 := by rw [pow_succ]
        rw [hexp, pow_mul, pow_two]

/-- Modular form of `jumpApply`; mathematically identical after the final
modulus, but without forming the unreduced power product. -/
def jumpApplyMod (z C : ℕ) : ℕ → ℕ → ℕ :=
  fun t x => (jumpApplyModAux z C t x).1

theorem jumpApplyMod_spec (z C t x : ℕ) :
    jumpApplyMod z C t x = jumpApply z t x % C := by
  exact (jumpApplyModAux_spec z C t x).1

def jumpMod (b C q x : ℕ) : ℕ :=
  jumpApplyMod (b^2) C (padicValNat 2 (q+1)+1) x

theorem jumpMod_spec (b C q x : ℕ) :
    jumpMod b C q (x%C)=(packedJump q b*x)%C := by
  rw [jumpMod,jumpApplyMod_spec,jumpApply_packed,Nat.mul_mod_mod]

/-- One batched update. No computation in an unchanged dyadic child.
The fixed smoothing factor is stored in the entry and never rebuilt
during the stream. A separate exact stream at b=1,C=0 checks mass. -/
def update (b C : ℕ) : ℕ → ℕ → List Entry → List Entry
  | _,_,[] => []
  | r,q,e::es =>
    let tail := if q%2=0 then es else update b C (r+1) (q/2) es
    let pre := (e.fixedFactor*e.word)%C
    let v := if q%2=0 then pre else
      (jumpMod (b^(2^(r+1))) C (q/2) pre + (tail.headD (defaultEntry C)).word)%C
    ⟨v,e.fixedFactor⟩::tail

def CacheRep (b C : ℕ) : ℕ → ℕ → List Entry → Prop
  | _,q,[] => q=0
  | r,q,e::es =>
    e.word=batched r q b%C ∧ e.fixedFactor=factor r b%C ∧
      CacheRep b C (r+1) (q/2) es

theorem head_word (b C r q : ℕ) (es : List Entry)
    (h : CacheRep b C r q es) :
    (es.headD (defaultEntry C)).word=batched r q b%C := by
  cases es with
  | nil =>
    have hq : q=0 := h
    subst q
    simp [defaultEntry,batched_zero]
  | cons e es => exact h.1

theorem update_length (b C r q : ℕ) (es : List Entry) :
    (update b C r q es).length=es.length := by
  induction es generalizing r q with
  | nil => rfl
  | cons e es ih =>
    by_cases he : q%2=0 <;> simp [update,he,ih]

theorem update_rep (b C r q : ℕ) (es : List Entry)
    (h : CacheRep b C r q es) (hcap : q+1<2^es.length) :
    CacheRep b C r (q+1) (update b C r q es) := by
  induction es generalizing r q with
  | nil => simp at hcap
  | cons e es ih =>
    obtain ⟨hw,hf,ht⟩ := h
    have hcap' : (q+1)/2<2^es.length := by
      simp only [List.length_cons,pow_succ] at hcap
      omega
    let tail := if q%2=0 then es else update b C (r+1) (q/2) es
    have ht' : CacheRep b C (r+1) ((q+1)/2) tail := by
      by_cases he : q%2=0
      · have hd : (q+1)/2=q/2 := by omega
        simpa only [tail,ite_eq_left he,hd] using ht
      · have hd : (q+1)/2=q/2+1 := by omega
        simpa only [tail,ite_eq_right he,hd] using ih (r+1) (q/2) ht (by omega)
    have hc := head_word b C (r+1) ((q+1)/2) tail ht'
    have hpre : (e.fixedFactor*e.word)%C=(factor r b*batched r q b)%C := by
      rw [hf,hw,← Nat.mul_mod]
    change (if q%2=0 then (e.fixedFactor*e.word)%C else
      (jumpMod (b^(2^(r+1))) C (q/2) ((e.fixedFactor*e.word)%C) +
      (tail.headD (defaultEntry C)).word)%C)=batched r (q+1) b%C ∧
      e.fixedFactor=factor r b%C ∧ CacheRep b C (r+1) ((q+1)/2) tail
    refine ⟨?_,hf,ht'⟩
    rw [hpre,batched_step]
    by_cases he : q%2=0
    · simp [he]
    · simp only [he,ite_false]
      rw [jumpMod_spec,hc,← Nat.add_mod]
      congr 1
      ring

def initial (b C : ℕ) : ℕ → ℕ → List Entry
  | 0,_ => []
  | d+1,r => ⟨1%C,factor r b%C⟩::initial b C d (r+1)

theorem initial_length (b C d r : ℕ) :
    (initial b C d r).length=d := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih => simp [initial,ih]

theorem initial_rep (b C d r : ℕ) :
    CacheRep b C r 0 (initial b C d r) := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    change 1%C=batched r 0 b%C ∧ factor r b%C=factor r b%C ∧
      CacheRep b C (r+1) (0/2) (initial b C d (r+1))
    exact ⟨by rw [batched_zero],rfl,ih _⟩

structure Stream where
  root : ℕ
  cache : List Entry

def Stream.Rep (b C m : ℕ) (s : Stream) : Prop :=
  s.root=packedEven m b%C ∧ CacheRep b C 0 m s.cache

def Stream.start (b C d : ℕ) : Stream := ⟨1%C,initial b C d 0⟩

def Stream.step (b C m : ℕ) (s : Stream) : Stream :=
  let es := update b C 0 m s.cache
  ⟨(jumpMod b C m s.root+(es.headD (defaultEntry C)).word)%C,es⟩

theorem Stream.start_rep (b C d : ℕ) : (Stream.start b C d).Rep b C 0 := by
  exact ⟨by simp [Stream.start,packedEven],initial_rep b C d 0⟩

theorem Stream.step_length (b C m : ℕ) (s : Stream) :
    (s.step b C m).cache.length=s.cache.length := by
  exact update_length b C 0 m s.cache

theorem Stream.step_rep (b C m : ℕ) (s : Stream)
    (h : s.Rep b C m) (hcap : m+1<2^s.cache.length) :
    (s.step b C m).Rep b C (m+1) := by
  have ht := update_rep b C 0 m s.cache h.2 hcap
  have hw := head_word b C 0 (m+1) _ ht
  refine ⟨?_,ht⟩
  change (jumpMod b C m s.root+( (update b C 0 m s.cache).headD (defaultEntry C)).word)%C =
    packedEven (m+1) b%C
  rw [h.1,jumpMod_spec,hw,← Nat.add_mod,root_step]

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.batched_step
#print axioms Swarm.BBFM7.LazyCarry.update_rep
#print axioms Swarm.BBFM7.LazyCarry.Stream.step_rep
