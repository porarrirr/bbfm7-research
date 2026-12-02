import Swarm.Contributions.BBFM7LazyExactPacked
import Swarm.Contributions.BBFM7StructuralReduction
import Mathlib.Tactic

/-!
A divide-and-conquer, lower-half packed checker. At each split the left
child retains TWO extra digits, so no Turan triple at a block boundary
is lost. Only the significant 48 bits of each coefficient are used
when they suffice; the fallback compares exact integer products.
-/

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.BBFM7.WholewordFinite
open Swarm.BBFM7.LazyExactPacked

/-- Binary search for the shift, using kernel-reducible Nat shifts.
Even if the search saturates, the subsequent bounds remain exact.
For values with at most 8192 bits this selects the leading 48 bits. -/
def findShift (x : ℕ) : ℕ → ℕ → ℕ
  | 0,e => e
  | t+1,e =>
    let k := e+2^t
    if 0 < (x >>> (47+k)) then findShift x t k else findShift x t e

def exponent (x : ℕ) : ℕ := findShift x 14 0

def low (x : ℕ) : ℕ := x / 2^(exponent x)

def high (x : ℕ) : ℕ := if exponent x = 0 then low x else low x+1

theorem bounds (x : ℕ) :
    low x * 2^(exponent x) ≤ x ∧ x ≤ high x * 2^(exponent x) := by
  constructor
  · exact Nat.div_mul_le_self _ _
  · unfold high
    split
    · rename_i h
      simp [low,h]
    · have h := Nat.mod_add_div x (2^(exponent x))
      have hh := Nat.mod_lt x (Nat.two_pow_pos (exponent x))
      unfold low
      rw [Nat.add_mul, one_mul]
      rw [Nat.mul_comm (2^(exponent x))] at h
      omega

def scaledLE (x e y f : ℕ) : Bool :=
  if e ≤ f then decide (x ≤ y*2^(f-e)) else decide (x*2^(e-f) ≤ y)

theorem scaledLE_sound (x e y f : ℕ) (h : scaledLE x e y f=true) :
    x*2^e ≤ y*2^f := by
  by_cases he : e≤f
  · have hh : x≤y*2^(f-e) := by simpa [scaledLE,he] using h
    calc
      _ ≤ (y*2^(f-e))*2^e := Nat.mul_le_mul_right _ hh
      _ = _ := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he]
  · have hf : f≤e := by omega
    have hh : x*2^(e-f)≤y := by simpa [scaledLE,he] using h
    calc
      _ = (x*2^(e-f))*2^f := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hf]
      _ ≤ _ := Nat.mul_le_mul_right _ hh

def quickCheck (a b c : ℕ) : Bool :=
  scaledLE (high a*high c) (exponent a+exponent c)
    (low b^2) (2*exponent b)

theorem quickCheck_sound (a b c : ℕ) (h : quickCheck a b c=true) :
    a*c≤b^2 := by
  have hh := scaledLE_sound _ _ _ _ h
  calc
    _ ≤ (high a*2^(exponent a))*(high c*2^(exponent c)) :=
      Nat.mul_le_mul (bounds a).2 (bounds c).2
    _ = (high a*high c)*2^(exponent a+exponent c) := by
      rw [pow_add]
      ring
    _ ≤ low b^2*2^(2*exponent b) := hh
    _ = (low b*2^(exponent b))^2 := by
      rw [show 2*exponent b=exponent b+exponent b by omega,pow_add]
      ring
    _ ≤ b^2 := by
      simp only [pow_two]
      exact Nat.mul_le_mul (bounds b).1 (bounds b).1

def triple (a b c : ℕ) : Bool :=
  if quickCheck a b c then true else decide (a*c≤b^2)

theorem triple_sound (a b c : ℕ) (h : triple a b c=true) : a*c≤b^2 := by
  cases hq : quickCheck a b c
  · simpa [triple,hq] using h
  · exact quickCheck_sound a b c hq

def digit (b x i : ℕ) : ℕ := x / b^i % b

theorem digit_div (b x h i : ℕ) :
    digit b (x/b^h) i = digit b x (h+i) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul,←pow_add]

/-- Discarding higher digits has exactly no effect below the cut. -/
theorem digit_mod (b x n i : ℕ) (hi : i<n) :
    digit b (x%b^n) i = digit b x i := by
  have hd : b^(i+1) ∣ b^n := ⟨b^(n-(i+1)), by
    rw [←pow_add,Nat.add_sub_of_le (by omega : i+1≤n)]⟩
  calc
    _ = (x%b^n%(b^i*b))/b^i := (Nat.mod_mul_right_div_self _ _ _).symm
    _ = (x%b^(i+1))/b^i := by rw [←pow_succ,Nat.mod_mod_of_dvd _ hd]
    _ = _ := by rw [pow_succ,Nat.mod_mul_right_div_self]; rfl

theorem digit_div_one (b x i : ℕ) :
    digit b (x/b) i = digit b x (i+1) := by
  have h := digit_div b x 1 i
  simpa [Nat.add_comm] using h

/-- Linear packed-digit scan. The state carries the next quotient and the
two leading digits, so each step performs one large division instead of
redecoding overlapping tree blocks. -/
def scanAux (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | n+1,x1,d0,d1 =>
    let x2 := x1/b
    let d2 := x2%b
    decide (d0*d2≤d1^2) && scanAux b n x2 d1 d2

def scanDigits (b n x : ℕ) : Bool :=
  scanAux b n (x/b) (x%b) ((x/b)%b)

theorem scanAux_sound (b n x x1 d0 d1 : ℕ)
    (hx1 : x1=x/b) (hd0 : d0=x%b) (hd1 : d1=x1%b)
    (h : scanAux b n x1 d0 d1=true) (j : ℕ) (hj : j<n) :
    digit b x j * digit b x (j+2) ≤ digit b x (j+1)^2 := by
  induction n generalizing x x1 d0 d1 j with
  | zero => omega
  | succ n ih =>
    simp only [scanAux] at h
    have hp := Bool.and_eq_true_iff.mp h
    cases j with
    | zero =>
      have hle : d0*((x1/b)%b)≤d1^2 := of_decide_eq_true hp.1
      have e0 : digit b x 0 = d0 := by simp [digit,hd0]
      have e1 : digit b x 1 = d1 := by simp [digit,hx1,hd1]
      have e2 : digit b x 2 = (x1/b)%b := by
        rw [digit]
        have hdiv : x/b^2 = x1/b := by
          rw [hx1,pow_two,← Nat.div_div_eq_div_mul]
        rw [hdiv]
      rw [e0,e1,e2]
      exact hle
    | succ j =>
      have hj' : j<n := by omega
      have hr := ih x1 (x1/b) d1 ((x1/b)%b) rfl hd1 rfl hp.2 j hj'
      rw [hx1] at hr
      simp only [digit_div_one] at hr
      simpa [Nat.add_assoc] using hr

theorem scanDigits_sound (b n x : ℕ)
    (h : scanDigits b n x=true) (j : ℕ) (hj : j<n) :
    digit b x j * digit b x (j+2) ≤ digit b x (j+1)^2 := by
  exact scanAux_sound b n x (x/b) (x%b) ((x/b)%b) rfl rfl rfl h j hj

/-- n centers are checked, starting at digit 1. The depth parameter is
retained for the certificate interface; the scan itself is linear in n. -/
def checkTree (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | _,n,x => scanDigits b n x

theorem checkTree_sound (b t n x : ℕ) (_hcap : n≤2^t)
    (h : checkTree b t n x=true) (j : ℕ) (hj : j<n) :
    digit b x j * digit b x (j+2) ≤ digit b x (j+1)^2 := by
  exact scanDigits_sound b n x h j hj

/-- Exact source coefficient digits, using the already protected packed
evaluation, without trusting a supplied coefficient list. -/
theorem source_digit (m b k : ℕ) (hm : packedEven m 1<b) :
    (digit b (packedEven m b) k : ℤ) = (numB (2*m)).coeff k := by
  let P := numB (2*m)
  let p := coeffList P (2*center (2*m))
  have he : listPoly p=P := listPoly_coeffList P _ (numB_support (2*m)) (numB_nonneg (2*m))
  have hv (a : ℕ) : Nat.ofDigits a p=packedEven m a := by
    have h : ((Nat.ofDigits a p : ℕ):ℤ)= (packedEven m a:ℤ) := by
      rw [←listPoly_eval,he,numB_eval_packed]
    exact_mod_cast h
  have hb : 0<b := by omega
  have hm' : Nat.ofDigits 1 p<b := by rwa [hv]
  have hmem : ∀ a∈p,a<b := fun a ha => (mem_le_ofDigits_one p ha).trans_lt hm'
  have hd := getD_eq_packed_digit p b hb hmem k
  have hc := congrArg (fun Q : ℤ[X] => Q.coeff k) he
  rw [listPoly_coeff,hd,hv] at hc
  exact hc

def rowCheck (m b mass x : ℕ) : Bool :=
  let c := center (2*m)
  let t := c.log2+1
  decide (mass<b ∧ c≤2^t) && checkTree b t c (x%b^(c+2))

theorem rowCheck_sound (m b : ℕ) (hm : 3≤m)
    (h : rowCheck m b (packedEven m 1) (packedEven m b)=true)
    (k : ℕ) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  let c := center (2*m)
  let t := c.log2+1
  change (decide (packedEven m 1<b ∧ c≤2^t) &&
    checkTree b t c (packedEven m b%b^(c+2)))=true at h
  have hp := Bool.and_eq_true_iff.mp h
  obtain ⟨hmass,hcap⟩ := of_decide_eq_true hp.1
  apply Swarm.BBFM7Structural.coefficientLC_of_lower_half _ c (numB_shape (2*m) (by omega)) _ k hk
  intro j hj hjc
  unfold Swarm.BBFM7Structural.CoefficientLC
  have hh := checkTree_sound b t c (packedEven m b%b^(c+2)) hcap hp.2 (j-1) (by omega)
  rw [show j-1+1=j by omega,show j-1+2=j+1 by omega] at hh
  rw [digit_mod b _ _ (j-1) (by omega),
    digit_mod b _ _ (j+1) (by omega),digit_mod b _ _ j (by omega)] at hh
  have hz : (digit b (packedEven m b) (j-1):ℤ)*(digit b (packedEven m b) (j+1):ℤ)≤
      (digit b (packedEven m b) j:ℤ)^2 := by exact_mod_cast hh
  rw [source_digit m b (j-1) hmass, source_digit m b (j+1) hmass,
    source_digit m b j hmass] at hz
  exact hz

/-- A kernel executable variant of #294, sharing its already audited
exact state invariant. The checker never decodes the whole row. -/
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
      rw [ite_eq_left h3,head_value 1 (m+1) ms' hm',
        head_value b (m+1) vs' hv'] at hr
      rw [he]
      exact rowCheck_sound (m+1) b h3 hr k hk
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

end Swarm.BBFM7.WholewordFinite

#print axioms Swarm.BBFM7.WholewordFinite.checkTree_sound
#print axioms Swarm.BBFM7.WholewordFinite.rowCheck_sound
#print axioms Swarm.BBFM7.WholewordFinite.certificate_sound
