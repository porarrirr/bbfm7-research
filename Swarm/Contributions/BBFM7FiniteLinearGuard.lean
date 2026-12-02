import Swarm.Contributions.BBFM7RadixInterval
import Swarm.Contributions.BBFM7ModularFiniteStream
import Mathlib.Tactic

/-!
A whole block of Turan inequalities follows from one rational tilt and
one signed guard-bit comparison. The tilt is only a witness: no
approximation or prior log-concavity is assumed. Inconclusive blocks
are bisected; singleton fallback uses the exact checker.
-/

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.BBFM7.FiniteLinearGuard
open Swarm.BBFM7.RadixInterval

private theorem half_pow (p : ℕ) (hp : 1≤p) :
    (2:ℕ)^p=2^(p-1)*2 := by
  conv_lhs => rw [show p=p-1+1 by omega]
  rw [pow_succ]

private theorem digit_sub (p x y : ℕ) (hxy : y≤x)
    (h : ∀ i, digit p i y≤digit p i x) (i : ℕ) :
    digit p i (x-y)=digit p i x-digit p i y := by
  induction i generalizing x y with
  | zero =>
    have hq : y/2^p≤x/2^p :=
      Nat.div_le_div hxy le_rfl (Nat.ne_of_gt (Nat.two_pow_pos p))
    have hmul := Nat.mul_le_mul_left (2^p) hq
    have hx := decompose p x
    have hy := decompose p y
    have h0 := h 0
    have he : x-y=2^p*(x/2^p-y/2^p)+(digit p 0 x-digit p 0 y) := by
      rw [Nat.mul_sub]
      omega
    have hd := digit_lt p 0 x
    rw [he,digit_cons_zero _ _ _ (by omega)]
  | succ i ih =>
    have hq : y/2^p≤x/2^p :=
      Nat.div_le_div hxy le_rfl (Nat.ne_of_gt (Nat.two_pow_pos p))
    have hmul := Nat.mul_le_mul_left (2^p) hq
    have hx := decompose p x
    have hy := decompose p y
    have h0 := h 0
    have he : x-y=2^p*(x/2^p-y/2^p)+(digit p 0 x-digit p 0 y) := by
      rw [Nat.mul_sub]
      omega
    have hd := digit_lt p 0 x
    rw [he,digit_cons_succ _ _ _ _ (by omega),
      ih _ _ hq (fun j => by simpa only [digit_div] using h (j+1))]
    simp only [digit_div]

/-- Geometric mask computed by a single exact division rather than
recursively constructing an entire sequence of large integers. -/
private theorem geom (p n : ℕ) (_hp : 1≤p) :
    laneMask p 1 n*(2^p-1)+1=(2^p)^n := by
  induction n with
  | zero => simp [laneMask]
  | succ n ih =>
    have hb : 0<(2:ℕ)^p := Nat.two_pow_pos p
    have he : (2:ℕ)^p-1+1=2^p := by omega
    simp only [laneMask, pow_one, Nat.reduceSub]
    calc
      _ = 2^p*(laneMask p 1 n*(2^p-1))+(2^p-1+1) := by ring
      _ = 2^p*(laneMask p 1 n*(2^p-1)+1) := by rw [he]; ring
      _ = _ := by rw [ih,pow_succ]; ring

def guardMask (p n : ℕ) : ℕ :=
    2^(p-1)*(((2^p)^n-1)/(2^p-1))

theorem guardMask_eq (p n : ℕ) (hp : 1≤p) :
    guardMask p n=2^(p-1)*laneMask p 1 n := by
  have hh := geom p n hp
  have hb : 1<(2:ℕ)^p := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hp
    norm_num at h
    omega
  have he : (2^p)^n-1=laneMask p 1 n*(2^p-1) := by omega
  unfold guardMask
  rw [he,Nat.mul_div_cancel _ (by omega : 0<2^p-1)]

theorem guardMask_digit (p n i : ℕ) (hp : 1≤p) :
    digit p i (guardMask p n)=if i<n then 2^(p-1) else 0 := by
  have hb := half_pow p hp
  have hg : 0<(2:ℕ)^(p-1) := Nat.two_pow_pos _
  rw [guardMask_eq _ _ hp,digit_mul_scalar]
  · rw [digit_laneMask _ _ _ _ hp]
    by_cases hi : i<n
    · simp [hi]
    · simp [hi]
  · intro j
    rw [digit_laneMask _ _ _ _ hp]
    by_cases hj : j<n
    · simp [hj]
      omega
    · simp [hj]

theorem guard_bit_sound (p n z i : ℕ) (hp : 1≤p) (hi : i<n)
    (hc : z &&& guardMask p n=guardMask p n) :
    2^(p-1)≤digit p i z := by
  have hj : p-1<p := by omega
  have hm := congrArg (fun x : ℕ => x.testBit (p-1)) (guardMask_digit p n i hp)
  rw [ite_eq_left hi,digit_bit,Nat.testBit_two_pow_self] at hm
  simp only [hj,decide_true,Bool.true_and] at hm
  have hz := congrArg (fun x : ℕ => x.testBit (p-1+p*i)) hc
  rw [Nat.testBit_and,hm,Bool.and_true] at hz
  apply Nat.ge_two_pow_of_testBit
  rw [digit_bit,hz]
  simp [hj]

/-- The same rational ratio can certify many centers. -/
theorem linear_implies (a b c u v : ℕ) (hu : 0<u) (hv : 0<v)
    (h : u^2*a+v^2*c≤2*u*v*b) : a*c≤b^2 := by
  have hZ : (u:ℤ)^2*(a:ℤ)+(v:ℤ)^2*(c:ℤ)≤2*(u:ℤ)*(v:ℤ)*(b:ℤ) := by
    exact_mod_cast h
  have hs :
      ((u:ℤ)^2*(a:ℤ)+(v:ℤ)^2*(c:ℤ))^2≤
        (2*(u:ℤ)*(v:ℤ)*(b:ℤ))^2 := by
    simp only [pow_two] at *
    exact mul_le_mul hZ hZ (by positivity) (by positivity)
  have hdiff := sq_nonneg ((u:ℤ)^2*(a:ℤ)-(v:ℤ)^2*(c:ℤ))
  have h4 : (4*(u:ℤ)^2*(v:ℤ)^2)*((a:ℤ)*(c:ℤ))≤
      (4*(u:ℤ)^2*(v:ℤ)^2)*(b:ℤ)^2 := by
    nlinarith only [hs,hdiff]
  have huZ : (0:ℤ)<u := by exact_mod_cast hu
  have hvZ : (0:ℤ)<v := by exact_mod_cast hv
  have hpos : (0:ℤ)<4*(u:ℤ)^2*(v:ℤ)^2 := by positivity
  exact_mod_cast (mul_le_mul_iff_of_pos_left hpos).mp h4

def slice (p off n x : ℕ) : ℕ := slicePacked p off n 0 x

theorem slice_digit (p off n x i : ℕ) :
    digit p i (slice p off n x)=if i<n then digit p (off+i) x else 0 := by
  simp [slice,digit_slicePacked]

theorem slice_bound (p off n x M : ℕ)
    (h : ∀ i, digit p i x≤M) (i : ℕ) :
    digit p i (slice p off n x)≤M := by
  rw [slice_digit]
  split <;> simp_all

def guardCheck (p n M u v x : ℕ) : Bool :=
  let a := slice p 0 n x
  let b := slice p 1 n x
  let c := slice p 2 n x
  let g := guardMask p n
  let pos := 2*u*v*b
  let neg := u^2*a+v^2*c
  let z := g+pos-neg
  decide (1≤p ∧ 0<u ∧ 0<v ∧
    (u^2+v^2+2*u*v)*M<2^(p-1) ∧ neg≤g+pos) &&
    decide (z &&& g=g)

/-- No borrow or carry, including outside the checked slice. -/
theorem guardCheck_sound (p n M u v x : ℕ)
    (hM : ∀ i, digit p i x≤M)
    (h : guardCheck p n M u v x=true) (i : ℕ) (hi : i<n) :
    digit p i x*digit p (i+2) x≤digit p (i+1) x^2 := by
  let a := slice p 0 n x
  let b := slice p 1 n x
  let c := slice p 2 n x
  let g := guardMask p n
  let pos := 2*u*v*b
  let neg := u^2*a+v^2*c
  let z := g+pos-neg
  change (decide (1≤p ∧ 0<u ∧ 0<v ∧
    (u^2+v^2+2*u*v)*M<2^(p-1) ∧ neg≤g+pos) &&
    decide (z &&& g=g))=true at h
  have hh := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hu,hv,hbudget,hglobal⟩ :=
    (of_decide_eq_true hh.1 : 1≤p ∧ 0<u ∧ 0<v ∧
      (u^2+v^2+2*u*v)*M<2^(p-1) ∧ neg≤g+pos)
  have hmask : z &&& g=g := of_decide_eq_true hh.2
  have hpow := half_pow p hp
  have hG : 0<(2:ℕ)^(p-1) := Nat.two_pow_pos _
  rw [Nat.add_mul,Nat.add_mul] at hbudget
  have ha (j : ℕ) : u^2*digit p j a≤u^2*M :=
    Nat.mul_le_mul_left _ (slice_bound p 0 n x M hM j)
  have hb (j : ℕ) : 2*u*v*digit p j b≤2*u*v*M :=
    Nat.mul_le_mul_left _ (slice_bound p 1 n x M hM j)
  have hc (j : ℕ) : v^2*digit p j c≤v^2*M :=
    Nat.mul_le_mul_left _ (slice_bound p 2 n x M hM j)
  have hda (j : ℕ) : digit p j (u^2*a)=u^2*digit p j a :=
    digit_mul_scalar _ _ _ (fun l => by have := ha l; omega) j
  have hdb (j : ℕ) : digit p j pos=2*u*v*digit p j b :=
    digit_mul_scalar _ _ _ (fun l => by have := hb l; omega) j
  have hdc (j : ℕ) : digit p j (v^2*c)=v^2*digit p j c :=
    digit_mul_scalar _ _ _ (fun l => by have := hc l; omega) j
  have hdn (j : ℕ) : digit p j neg=u^2*digit p j a+v^2*digit p j c := by
    change digit p j (u^2*a+v^2*c)=_
    rw [digit_add _ _ _ (fun l => by
      rw [hda,hdc]
      have := ha l
      have := hc l
      omega),hda,hdc]
  have hdg (j : ℕ) : digit p j g=if j<n then 2^(p-1) else 0 :=
    guardMask_digit p n j hp
  have hdpos (j : ℕ) : digit p j (g+pos)=digit p j g+digit p j pos := by
    apply digit_add
    intro l
    rw [hdg,hdb]
    have := hb l
    split <;> omega
  have hlocal (j : ℕ) : digit p j neg≤digit p j (g+pos) := by
    rw [hdn,hdpos,hdg,hdb]
    by_cases hj : j<n
    · rw [ite_eq_left hj]
      have := ha j
      have := hc j
      omega
    · rw [ite_eq_right hj]
      simp [a,b,c,slice_digit,hj]
  have hz : digit p i z=digit p i (g+pos)-digit p i neg :=
    digit_sub _ _ _ hglobal hlocal i
  have hbit := guard_bit_sound p n z i hp hi hmask
  rw [hz,hdpos,hdg,ite_eq_left hi,hdb,hdn] at hbit
  have hn : u^2*digit p i a+v^2*digit p i c≤2*u*v*digit p i b := by omega
  have hlin := linear_implies _ _ _ u v hu hv hn
  simpa [a,b,c,slice_digit,hi,Nat.add_comm] using hlin

def choose (p n x : ℕ) : ℕ :=
  let j := n/2
  let a := digit p j x
  let b := digit p (j+1) x
  let c := digit p (j+2) x
  ((2^20*b/a)+(2^20*c/b))/2

def shortCheck (p M n x : ℕ) : Bool :=
  decide (n≤256) && guardCheck p n M (choose p n x) (2^20) x

def checkTree (p M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,n,x => if n=0 then true else shortCheck p M n x ||
      decide (digit p 0 x*digit p 2 x≤digit p 1 x^2)
  | t+1,n,x => if n=0 then true else shortCheck p M n x ||
      (checkTree p M t (min n (2^t)) (slice p 0 (2^t+2) x) &&
       checkTree p M t (n-2^t) (slice p (2^t) (n-2^t+2) x))

theorem checkTree_sound (p M t n x : ℕ) (hcap : n≤2^t)
    (hM : ∀ j, digit p j x≤M) (h : checkTree p M t n x=true)
    (i : ℕ) (hi : i<n) :
    digit p i x*digit p (i+2) x≤digit p (i+1) x^2 := by
  induction t generalizing n x i with
  | zero =>
    have hn : n=1 := by simp at hcap; omega
    have hi0 : i=0 := by omega
    subst n
    subst i
    cases hg : shortCheck p M 1 x with
    | false =>
      simpa [checkTree,hg] using h
    | true =>
      exact guardCheck_sound _ _ _ _ _ _ hM (Bool.and_eq_true_iff.mp hg).2 0 (by decide)
  | succ t ih =>
    have hn : n≠0 := by omega
    cases hg : shortCheck p M n x with
    | true =>
      exact guardCheck_sound _ _ _ _ _ _ hM (Bool.and_eq_true_iff.mp hg).2 i hi
    | false =>
      simp only [checkTree,ite_eq_right hn,hg,Bool.false_or] at h
      have hh := Bool.and_eq_true_iff.mp h
      rw [pow_succ] at hcap
      by_cases hl : i<2^t
      · have hmin : i<min n (2^t) := lt_min hi hl
        have ht := ih _ _ (min_le_right _ _) (slice_bound _ _ _ _ _ hM) hh.1 i hmin
        rw [slice_digit,ite_eq_left (by omega : i<2^t+2),Nat.zero_add,
          slice_digit,ite_eq_left (by omega : i+2<2^t+2),Nat.zero_add,
          slice_digit,ite_eq_left (by omega : i+1<2^t+2),Nat.zero_add] at ht
        exact ht
      · have hsub : i-2^t<n-2^t := by omega
        have ht := ih _ _ (by omega : n-2^t≤2^t) (slice_bound _ _ _ _ _ hM) hh.2 (i-2^t) hsub
        rw [slice_digit,ite_eq_left (by omega : i-2^t<n-2^t+2),
          slice_digit,ite_eq_left (by omega : i-2^t+2<n-2^t+2),
          slice_digit,ite_eq_left (by omega : i-2^t+1<n-2^t+2)] at ht
        simpa only [←Nat.add_assoc,show 2^t+(i-2^t)=i by omega] using ht

end Swarm.BBFM7.FiniteLinearGuard

#print axioms Swarm.BBFM7.FiniteLinearGuard.guardCheck_sound
#print axioms Swarm.BBFM7.FiniteLinearGuard.checkTree_sound
