import BBFM.Binary.Unimodality.PackedBinary
import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Exact multi-radix memoization of the protected packedEven recurrence.
No outward rounding, no externally supplied coefficient lists, and no
native evaluation premise. This is an alternative to the layered
coefficient replay; only the dyadic child whose index changes is updated.
-/

open Polynomial Finset BinaryResearch BinaryCertificate

namespace Swarm.BBFM7.LazyExactPacked

def jumpApply (z : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t+1, x =>
    let a := jumpApply z t x
    a + a*z^(2^t)

theorem jumpApply_prod (z t x : ℕ) :
    jumpApply z t x = (∏ j ∈ range t, (1+z^(2^j)))*x := by
  induction t with
  | zero => simp [jumpApply]
  | succ t ih =>
    rw [jumpApply, ih, Finset.prod_range_succ]
    ring

theorem packedJump_prod (m b : ℕ) :
    packedJump m b = ∏ j ∈ range (padicValNat 2 (m+1)+1), (1+(b^2)^(2^j)) := by
  have h : (packedJump m b : ℤ) =
      ∏ j ∈ range (padicValNat 2 (m+1)+1), (1+(b:ℤ)^(2^(j+1))) := by
    rw [← jump_eval_packed, jump_carry_product]
    simp [eval_prod]
  have hh : packedJump m b =
      ∏ j ∈ range (padicValNat 2 (m+1)+1), (1+b^(2^(j+1))) := by
    exact_mod_cast h
  rw [hh]
  apply Finset.prod_congr rfl
  intro j _
  rw [← pow_mul, pow_succ']

theorem jumpApply_packed (m b x : ℕ) :
    jumpApply (b^2) (padicValNat 2 (m+1)+1) x = packedJump m b*x := by
  rw [jumpApply_prod, packedJump_prod]

structure Entry where
  value : ℕ
  smooth : ℕ

def entryInit : Entry := ⟨1,1⟩

def smoothNext (b x : ℕ) : ℕ := x + 2*b*x + b^2*x

theorem smoothNext_pow (b q : ℕ) :
    smoothNext b ((1+b)^(2*q)) = (1+b)^(2*(q+1)) := by
  rw [show 2*(q+1)=2*q+2 by omega, pow_add]
  unfold smoothNext
  ring

/-- A level with current index q caches P_q evaluated at b and its
smoothing factor. Only odd q require advancing the dyadic child. -/
def step : ℕ → ℕ → List Entry → List Entry
  | _,_,[] => []
  | b,q,s::ss =>
    let tail := if q%2=0 then ss else step (b^2) (q/2) ss
    let sm := smoothNext b s.smooth
    ⟨jumpApply (b^2) (padicValNat 2 (q+1)+1) s.value +
      sm*(tail.headD entryInit).value, sm⟩ :: tail

def CacheRep : ℕ → ℕ → List Entry → Prop
  | _,q,[] => q=0
  | b,q,s::ss =>
    s.value=packedEven q b ∧ s.smooth=(1+b)^(2*q) ∧
      CacheRep (b^2) (q/2) ss

theorem head_value (b q : ℕ) (ss : List Entry) (h : CacheRep b q ss) :
    (ss.headD entryInit).value = packedEven q b := by
  cases ss with
  | nil =>
    have hq : q=0 := h
    subst q
    simp [entryInit, packedEven]
  | cons s ss => exact h.1

theorem step_length (b q : ℕ) (ss : List Entry) :
    (step b q ss).length=ss.length := by
  induction ss generalizing b q with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : q%2=0 <;> simp [step,h,ih]

theorem step_rep (b q : ℕ) (ss : List Entry)
    (h : CacheRep b q ss) (hcap : q+1<2^ss.length) :
    CacheRep b (q+1) (step b q ss) := by
  induction ss generalizing b q with
  | nil => simp at hcap
  | cons s ss ih =>
    have hv : s.value=packedEven q b := h.1
    have hs : s.smooth=(1+b)^(2*q) := h.2.1
    have ht : CacheRep (b^2) (q/2) ss := h.2.2
    have hc : (q+1)/2<2^ss.length := by
      simp only [List.length_cons, pow_succ] at hcap
      omega
    let tail := if q%2=0 then ss else step (b^2) (q/2) ss
    have htail : CacheRep (b^2) ((q+1)/2) tail := by
      by_cases he : q%2=0
      · have hd : (q+1)/2=q/2 := by omega
        simpa only [tail, ite_eq_left he, hd] using ht
      · have hd : (q+1)/2=q/2+1 := by omega
        have hcap' : q/2+1<2^ss.length := by omega
        simpa only [tail, ite_eq_right he, hd] using ih (b^2) (q/2) ht hcap'
    have hsm : smoothNext b s.smooth = (1+b)^(2*(q+1)) := by
      rw [hs, smoothNext_pow]
    have hchild := head_value (b^2) ((q+1)/2) tail htail
    change (jumpApply (b^2) (padicValNat 2 (q+1)+1) s.value +
      smoothNext b s.smooth*(tail.headD entryInit).value =
      packedEven (q+1) b) ∧
      smoothNext b s.smooth=(1+b)^(2*(q+1)) ∧
      CacheRep (b^2) ((q+1)/2) tail
    refine ⟨?_,hsm,htail⟩
    rw [jumpApply_packed, hv, hsm, hchild, packedEven,
      show 2*(q+1)=2*q+2 by omega]

def initial (d : ℕ) : List Entry := List.replicate d entryInit

theorem initial_rep (b d : ℕ) : CacheRep b 0 (initial d) := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    change entryInit.value = packedEven 0 b ∧ entryInit.smooth = (1+b)^(2*0) ∧
      CacheRep (b^2) 0 (initial d)
    exact ⟨by simp [entryInit, packedEven], by simp [entryInit], ih _⟩

theorem initial_length (d : ℕ) : (initial d).length=d := by
  simp [initial]

/-- Balanced digit extraction. Each recursive call splits its own word;
unlike repeated division of the original word, the total input-word
volume at each depth is only the original word volume. -/
def decode (b : ℕ) : ℕ → ℕ → List ℕ
  | 0,x => [x%b]
  | t+1,x =>
    let B := b^(2^t)
    decode b t (x%B) ++ decode b t (x/B)

theorem decode_length (b t x : ℕ) : (decode b t x).length=2^t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [decode, List.length_append, ih, pow_succ]
    omega

theorem decode_bound (b t x : ℕ) (hb : 0<b) :
    ∀ a ∈ decode b t x, a<b := by
  induction t generalizing x with
  | zero =>
    intro a ha
    simp only [decode, List.mem_singleton] at ha
    subst a
    exact Nat.mod_lt _ hb
  | succ t ih =>
    intro a ha
    simp only [decode, List.mem_append] at ha
    rcases ha with ha|ha
    · exact ih _ a ha
    · exact ih _ a ha

theorem ofDigits_append (b : ℕ) (xs ys : List ℕ) :
    Nat.ofDigits b (xs++ys)=Nat.ofDigits b xs+b^xs.length*Nat.ofDigits b ys := by
  induction xs with
  | nil => simp [Nat.ofDigits]
  | cons a xs ih =>
    simp only [List.cons_append, Nat.ofDigits, Nat.cast_id, List.length_cons,
      pow_succ, ih]
    ring

theorem decode_value (b t x : ℕ) (hb : 0<b) (hx : x<b^(2^t)) :
    Nat.ofDigits b (decode b t x)=x := by
  induction t generalizing x with
  | zero =>
    have hx' : x<b := by simpa using hx
    simp [decode, Nat.mod_eq_of_lt hx']
  | succ t ih =>
    have hB : 0<b^(2^t) := by positivity
    have hxx : x<b^(2^t)*b^(2^t) := by
      have hexp : 2^(t+1)=2^t+2^t := by ring
      rwa [hexp,pow_add] at hx
    have hq : x/b^(2^t)<b^(2^t) :=
      (Nat.div_lt_iff_lt_mul hB).2 hxx
    rw [decode, ofDigits_append, decode_length,
      ih _ (Nat.mod_lt _ hB), ih _ hq]
    exact Nat.mod_add_div x _

/-- Check exact triples, with zero padding beyond the decoded word. -/
def checkLC : List ℕ → Bool
  | a::b::c::t => decide (a*c≤b^2) && checkLC (b::c::t)
  | _ => true

theorem checkLC_at (xs : List ℕ) (h : checkLC xs=true) (j : ℕ) :
    xs[j]?.getD 0*xs[j+2]?.getD 0≤(xs[j+1]?.getD 0)^2 := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a xs =>
      cases xs with
      | nil => simp
      | cons b xs =>
        cases xs with
        | nil => simp
        | cons c t =>
          simp only [checkLC, Bool.and_eq_true, decide_eq_true_eq] at h
          simpa using h.1
  | succ j ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      have hh : checkLC xs=true := by
        cases xs with
        | nil => rfl
        | cons b xs =>
          cases xs with
          | nil => rfl
          | cons c t =>
            simp only [checkLC, Bool.and_eq_true, decide_eq_true_eq] at h
            exact h.2
      simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using ih xs hh

def rowCheck (m b mass value : ℕ) : Bool :=
  let t := Nat.log2 (2*center (2*m))+1
  decide (mass<b) && (decide (value<b^(2^t)) && checkLC (decode b t value))

theorem rowCheck_sound (m b : ℕ)
    (h : rowCheck m b (packedEven m 1) (packedEven m b)=true)
    (k : ℕ) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  let t := Nat.log2 (2*center (2*m))+1
  change (decide (packedEven m 1<b) &&
    (decide (packedEven m b<b^(2^t)) &&
      checkLC (decode b t (packedEven m b))))=true at h
  have hp := Bool.and_eq_true_iff.mp h
  have hq := Bool.and_eq_true_iff.mp hp.2
  have hm : packedEven m 1<b := of_decide_eq_true hp.1
  have hb : 0<b := by omega
  have hv : packedEven m b<b^(2^t) := of_decide_eq_true hq.1
  let p := decode b t (packedEven m b)
  have he : listPoly p = numB (2*m) :=
    numB_eq_of_packed m b p hm (decode_bound b t _ hb)
      (decode_value b t _ hb hv)
  rw [← he]
  simp only [listPoly_coeff]
  have hh := checkLC_at p hq.2 (k-1)
  rw [show k-1+2=k+1 by omega, show k-1+1=k by omega] at hh
  exact_mod_cast hh

/-- Both the radix-one mass and the chosen large-radix value advance
using the same exact cache. No input certificate data are trusted. -/
def replay : ℕ → ℕ → ℕ → List Entry → List Entry → Bool
  | 0,_,_,_,_ => true
  | n+1,b,m,ms,vs =>
    let ms' := step 1 m ms
    let vs' := step b m vs
    (if 3≤m+1 then rowCheck (m+1) b
      (ms'.headD entryInit).value (vs'.headD entryInit).value else true) &&
      replay n b (m+1) ms' vs'

theorem replay_sound (n b m : ℕ) (ms vs : List Entry)
    (hmrep : CacheRep 1 m ms) (hvrep : CacheRep b m vs)
    (hcapm : m+n<2^ms.length) (hcapv : m+n<2^vs.length)
    (h : replay n b m ms vs=true)
    (j k : ℕ) (hj : 3≤j) (hlo : m<j) (hhi : j≤m+n) (hk : 1≤k) :
    (numB (2*j)).coeff (k-1)*(numB (2*j)).coeff (k+1)≤
      ((numB (2*j)).coeff k)^2 := by
  induction n generalizing m ms vs with
  | zero => omega
  | succ n ih =>
    let ms' := step 1 m ms
    let vs' := step b m vs
    have hm' : CacheRep 1 (m+1) ms' := step_rep 1 m ms hmrep (by omega)
    have hv' : CacheRep b (m+1) vs' := step_rep b m vs hvrep (by omega)
    have hcm : m+1+n<2^ms'.length := by
      rw [show ms'.length=ms.length from step_length 1 m ms]
      omega
    have hcv : m+1+n<2^vs'.length := by
      rw [show vs'.length=vs.length from step_length b m vs]
      omega
    change ((if 3≤m+1 then rowCheck (m+1) b
      (ms'.headD entryInit).value (vs'.headD entryInit).value else true) &&
      replay n b (m+1) ms' vs')=true at h
    have hp := Bool.and_eq_true_iff.mp h
    by_cases he : j=m+1
    · have h3 : 3≤m+1 := by omega
      have hr := hp.1
      rw [ite_eq_left h3, head_value 1 (m+1) ms' hm',
        head_value b (m+1) vs' hv'] at hr
      rw [he]
      exact rowCheck_sound (m+1) b hr k hk
    · exact ih (m+1) ms' vs' hm' hv' hcm hcv hp.2
        (by omega) (by omega)

def certificate (M p d : ℕ) : Bool :=
  replay M (2^p) 0 (initial d) (initial d)

theorem certificate_sound (M p d : ℕ) (hcap : M<2^d)
    (h : certificate M p d=true)
    (m k : ℕ) (hm : 3≤m) (hhi : m≤M) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  exact replay_sound M (2^p) 0 (initial d) (initial d)
    (initial_rep 1 d) (initial_rep _ d)
    (by simpa [initial_length] using hcap)
    (by simpa [initial_length] using hcap) h m k hm (by omega) (by omega) hk

/-- Candidate conditional endpoint matching the newer direct-source
analytic cutoff 2048. The Boolean premise remains to be proved. -/
theorem finite_through2047 (h : certificate 2047 8192 11=true)
    (m k : ℕ) (hm : 3≤m) (hhi : m≤2047) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 :=
  certificate_sound 2047 8192 11 (by decide) h m k hm hhi hk

end Swarm.BBFM7.LazyExactPacked

#print axioms Swarm.BBFM7.LazyExactPacked.step_rep
#print axioms Swarm.BBFM7.LazyExactPacked.decode_value
#print axioms Swarm.BBFM7.LazyExactPacked.certificate_sound
