import Swarm.Contributions.BBFM7WholewordFinite
import Swarm.Contributions.BBFM7ShiftStreamReplay

/-!
Fixed-radix modular shift-only stream. In contrast to the exact cache
in WholewordFinite, this uses no large packed convolution. The invariant
is equality modulo a fixed power of the radix, not an assertion about
intermediate digits. Carry-freeness is needed only at the final source
row, where the separately generated radix-one mass certifies it.
-/

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.BBFM7.ModularFiniteStream
open Swarm.BBFM7.ShiftStream

def value : ℕ → ℕ → ℕ → ℕ
  | 0,m,b => packedEven m b
  | r+1,m,b => (1+b)^(2*m)*value r (m/2) (b^2)

theorem value_eval (r m b : ℕ) :
    (value r m b : ℤ) = (row r m).eval (b:ℤ) := by
  induction r generalizing m b with
  | zero => simp [value,row,numB_eval_packed]
  | succ r ih => simp [value,row,ih,eval_comp]

def opVal (b : ℕ) : MaskOp → ℕ
  | .pair w => 1+b^w
  | .square w => (1+b^w)^2

def opsVal (b : ℕ) : List MaskOp → ℕ
  | [] => 1
  | a::ops => opVal b a*opsVal b ops

theorem opVal_eval (b : ℕ) (a : MaskOp) :
    (opVal b a:ℤ) = a.poly.eval (b:ℤ) := by
  cases a <;> simp [opVal,MaskOp.poly]

theorem opsVal_eval (b : ℕ) (ops : List MaskOp) :
    (opsVal b ops:ℤ) = (opsPoly ops).eval (b:ℤ) := by
  induction ops with
  | nil => simp [opsVal,opsPoly]
  | cons a ops ih => simp [opsVal,opsPoly,opVal_eval,ih]

/-- Integer evaluation of the checked literal layer recurrence. -/
theorem value_step (r m b : ℕ) :
    value r (m+1) b =
      opsVal b (maskOps r m 1)*value r m b+
        (if carry r m then value (r+1) (m+1) b else 0) := by
  have hm : (opsVal b (maskOps r m 1):ℤ)=(mask r m).eval (b:ℤ) := by
    rw [opsVal_eval,maskOps_poly,pow_one,comp_X]
  have hc : ((if carry r m then value (r+1) (m+1) b else 0 : ℕ):ℤ) =
      (if carry r m then row (r+1) (m+1) else 0).eval (b:ℤ) := by
    cases h : carry r m <;> simp [value_eval]
  have he : (value r (m+1) b:ℤ)=
      ((opsVal b (maskOps r m 1)*value r m b+
        (if carry r m then value (r+1) (m+1) b else 0):ℕ):ℤ) := by
    rw [Nat.cast_add,Nat.cast_mul,hm,value_eval r m b,hc,
      ←eval_mul,←eval_add,←row_step]
    exact value_eval r (m+1) b
  exact_mod_cast he

theorem value_zero (r b : ℕ) : value r 0 b=1 := by
  have h := value_eval r 0 b
  rw [row_zero_index,eval_one] at h
  exact_mod_cast h

private theorem mul_mod_left' (x y c : ℕ) :
    (x%c*y)%c = (x*y)%c := by
  calc
    _ = (x%c%c*(y%c))%c := Nat.mul_mod _ _ _
    _ = _ := by rw [Nat.mod_mod,←Nat.mul_mod]

def pairWord (p c w x : ℕ) : ℕ :=
  (x+(x <<< (p*w)))%c

/-- Direct congruence, valid for ANY modulus, including c=0 (exact
arithmetic in Nat). No rounded or unchecked intermediate digits. -/
theorem pairWord_spec (p c w x : ℕ) :
    pairWord p c w (x%c) = ((1+(2^p)^w)*x)%c := by
  unfold pairWord
  rw [Nat.shiftLeft_eq,pow_mul]
  calc
    _ = (x%c%c+(x%c*(2^p)^w)%c)%c := Nat.add_mod _ _ _
    _ = (x%c+(x*(2^p)^w)%c)%c := by rw [Nat.mod_mod,mul_mod_left']
    _ = (x+x*(2^p)^w)%c := (Nat.add_mod _ _ _).symm
    _ = _ := by congr 1; ring

def applyWord (p c : ℕ) (a : MaskOp) (x : ℕ) : ℕ :=
  match a with
  | .pair w => pairWord p c w x
  | .square w => pairWord p c w (pairWord p c w x)

theorem applyWord_spec (p c : ℕ) (a : MaskOp) (x : ℕ) :
    applyWord p c a (x%c) = (opVal (2^p) a*x)%c := by
  cases a with
  | pair w => exact pairWord_spec p c w x
  | square w =>
    simp only [applyWord,pairWord_spec,opVal]
    congr 1
    ring

def applyWords (p c : ℕ) : List MaskOp → ℕ → ℕ
  | [],x => x
  | a::ops,x => applyWords p c ops (applyWord p c a x)

theorem applyWords_spec (p c : ℕ) (ops : List MaskOp) (x : ℕ) :
    applyWords p c ops (x%c) = (opsVal (2^p) ops*x)%c := by
  induction ops generalizing x with
  | nil => simp [applyWords,opsVal]
  | cons a ops ih =>
    rw [applyWords,applyWord_spec,ih,opsVal]
    congr 1
    ring

def nextWords (p c m : ℕ) : ℕ → List ℕ → List ℕ
  | _,[] => []
  | r,x::xs =>
    let tail := nextWords p c m (r+1) xs
    let a := applyWords p c (maskOps r m 1) x
    (if carry r m then (a+tail.headD (1%c))%c else a)::tail

def Rep (m p c : ℕ) : ℕ → List ℕ → Prop
  | _,[] => True
  | r,x::xs => x=value r m (2^p)%c ∧ Rep m p c (r+1) xs

theorem next_length (p c m r : ℕ) (xs : List ℕ) :
    (nextWords p c m r xs).length=xs.length := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => simp [nextWords,ih]

theorem head_rep (m p c r : ℕ) (xs : List ℕ) (hne : xs≠[])
    (h : Rep m p c r xs) :
    xs.headD (1%c)=value r m (2^p)%c := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact h.1

theorem next_rep (m p c r : ℕ) (xs : List ℕ)
    (h : Rep m p c r xs) (hcap : m+1<2^(r+xs.length-1)) :
    Rep (m+1) p c r (nextWords p c m r xs) := by
  induction xs generalizing r with
  | nil => trivial
  | cons x xs ih =>
    have hx : x=value r m (2^p)%c := h.1
    have ht : Rep m p c (r+1) xs := h.2
    have ha : applyWords p c (maskOps r m 1) x =
        (opsVal (2^p) (maskOps r m 1)*value r m (2^p))%c := by
      rw [hx,applyWords_spec]
    have hrec := value_step r m (2^p)
    cases xs with
    | nil =>
      have htop : m+1<2^r := by simpa using hcap
      have hc := carry_false_of_lt r m htop
      have he : applyWords p c (maskOps r m 1) x=value r (m+1) (2^p)%c := by
        rw [ha,hrec,hc]
        simp
      exact ⟨by simpa [nextWords,hc] using he,trivial⟩
    | cons y ys =>
      have hcap' : m+1<2^((r+1)+(y::ys).length-1) := by
        convert hcap using 1
        simp
        omega
      let tail := nextWords p c m (r+1) (y::ys)
      have htnew : Rep (m+1) p c (r+1) tail := ih (r+1) ht hcap'
      have hne : tail≠[] := by
        intro hh
        have hl := next_length p c m (r+1) (y::ys)
        change tail.length=(y::ys).length at hl
        rw [hh] at hl
        simp at hl
      have hb := head_rep (m+1) p c (r+1) tail hne htnew
      by_cases hc : carry r m=true
      · have he : (applyWords p c (maskOps r m 1) x+tail.headD (1%c))%c =
            value r (m+1) (2^p)%c := by
          rw [ha,hb,←Nat.add_mod,hrec,hc]
          simp
        exact ⟨by simpa [nextWords,hc,tail] using he,htnew⟩
      · have hc' : carry r m=false := by cases hh : carry r m <;> simp_all
        have he : applyWords p c (maskOps r m 1) x=value r (m+1) (2^p)%c := by
          rw [ha,hrec,hc']
          simp
        exact ⟨by simpa [nextWords,hc'] using he,htnew⟩

def init (d c : ℕ) : List ℕ := List.replicate d (1%c)

theorem init_rep (d p c r : ℕ) : Rep 0 p c r (init d c) := by
  induction d generalizing r with
  | zero => trivial
  | succ d ih =>
    change 1%c=value r 0 (2^p)%c ∧ Rep 0 p c (r+1) (init d c)
    exact ⟨by rw [value_zero],ih _⟩

/-- The row checker already discards higher digits. A once-truncated
source value therefore gives exactly the same Boolean, without assuming
that the full row fits the smaller word. -/
theorem rowCheck_mod (m b N mass x : ℕ) (h : center (2*m)+2≤N) :
    WholewordFinite.rowCheck m b mass (x%b^N) =
      WholewordFinite.rowCheck m b mass x := by
  unfold WholewordFinite.rowCheck
  dsimp only
  have hd : b^(center (2*m)+2) ∣ b^N :=
    ⟨b^(N-(center (2*m)+2)),by rw [←pow_add,Nat.add_sub_of_le h]⟩
  rw [Nat.mod_mod_of_dvd x hd]

/-- Fixed digit budget N throughout. Parallel p=0,c=0 stream computes
the exact mass, so the source-digit guard is independently certified. -/
def replay (p N : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0,_,_,_ => true
  | n+1,m,ms,vs =>
    let c := (2^p)^N
    let ms' := nextWords 0 0 m 0 ms
    let vs' := nextWords p c m 0 vs
    (if 3≤m+1 then
      decide (center (2*(m+1))+2≤N) &&
      WholewordFinite.rowCheck (m+1) (2^p) (ms'.headD 1) (vs'.headD (1%c))
      else true) &&
    replay p N n (m+1) ms' vs'

theorem replay_sound (p N n m : ℕ) (ms vs : List ℕ)
    (hm : Rep m 0 0 0 ms) (hv : Rep m p ((2^p)^N) 0 vs)
    (hml : 1≤ms.length) (hvl : 1≤vs.length)
    (hmc : m+n<2^(ms.length-1)) (hvc : m+n<2^(vs.length-1))
    (h : replay p N n m ms vs=true)
    (j k : ℕ) (hj : 3≤j) (hlo : m<j) (hhi : j≤m+n) (hk : 1≤k) :
    (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1)≤
      ((numB (2*j)).coeff k)^2 := by
  induction n generalizing m ms vs with
  | zero => omega
  | succ n ih =>
    let c := (2^p)^N
    let ms' := nextWords 0 0 m 0 ms
    let vs' := nextWords p c m 0 vs
    have hm' : Rep (m+1) 0 0 0 ms' := next_rep m 0 0 0 ms hm (by simp; omega)
    have hv' : Rep (m+1) p c 0 vs' := next_rep m p c 0 vs hv (by simp; omega)
    have hml' : ms'.length=ms.length := next_length 0 0 m 0 ms
    have hvl' : vs'.length=vs.length := next_length p c m 0 vs
    have hmc' : m+1+n<2^(ms'.length-1) := by rw [hml']; omega
    have hvc' : m+1+n<2^(vs'.length-1) := by rw [hvl']; omega
    change ((if 3≤m+1 then decide (center (2*(m+1))+2≤N) &&
      WholewordFinite.rowCheck (m+1) (2^p) (ms'.headD 1) (vs'.headD (1%c))
      else true) && replay p N n (m+1) ms' vs')=true at h
    have hp := Bool.and_eq_true_iff.mp h
    by_cases he : j=m+1
    · have h3 : 3≤m+1 := by omega
      have hmn : ms'≠[] := by intro hz; rw [hz] at hml'; simp at hml'; omega
      have hvn : vs'≠[] := by intro hz; rw [hz] at hvl'; simp at hvl'; omega
      have hmhead : ms'.headD 1=packedEven (m+1) 1 := by
        simpa [value] using head_rep (m+1) 0 0 0 ms' hmn hm'
      have hvhead : vs'.headD (1%c)=packedEven (m+1) (2^p)%c := by
        simpa [value] using head_rep (m+1) p c 0 vs' hvn hv'
      have hr := hp.1
      rw [ite_eq_left h3,hmhead,hvhead] at hr
      have hq := Bool.and_eq_true_iff.mp hr
      have hcN : center (2*(m+1))+2≤N := of_decide_eq_true hq.1
      have hs := hq.2
      change WholewordFinite.rowCheck (m+1) (2^p) (packedEven (m+1) 1)
        (packedEven (m+1) (2^p)%(2^p)^N)=true at hs
      rw [rowCheck_mod _ _ _ _ _ hcN] at hs
      rw [he]
      exact WholewordFinite.rowCheck_sound (m+1) (2^p) h3 hs k hk
    · exact ih (m+1) ms' vs' hm' hv'
        (by rw [hml']; exact hml) (by rw [hvl']; exact hvl)
        hmc' hvc' hp.2 (by omega) (by omega)

def certificate (M p N d : ℕ) : Bool :=
  replay p N M 0 (init d 0) (init d ((2^p)^N))

theorem certificate_sound (M p N d : ℕ) (hd : 1≤d) (hcap : M<2^(d-1))
    (h : certificate M p N d=true)
    (m k : ℕ) (hm : 3≤m) (hhi : m≤M) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  exact replay_sound p N M 0 (init d 0) (init d ((2^p)^N))
    (init_rep d 0 0 0) (init_rep d p ((2^p)^N) 0)
    (by simpa [init] using hd) (by simpa [init] using hd)
    (by simpa [init] using hcap) (by simpa [init] using hcap)
    h m k hm (by omega) (by omega) hk

theorem finite_through4095 (h : certificate 2047 8192 20483 12=true)
    (n k : ℕ) (hn : 6≤n) (hhi : n≤4095) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [numB_reduce_half n]
  exact certificate_sound 2047 8192 20483 12 (by decide) (by decide)
    h (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.ModularFiniteStream

#print axioms Swarm.BBFM7.ModularFiniteStream.next_rep
#print axioms Swarm.BBFM7.ModularFiniteStream.certificate_sound
#print axioms Swarm.BBFM7.ModularFiniteStream.finite_through4095
