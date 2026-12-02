import Swarm.Contributions.BBFM7CentralConcreteBand
import Swarm.Contributions.BBFM7LazyExactPacked

/-!
Tilt-independent source replay. Store the leading dyadic intervals of
the unweighted source digits; a rational tilt never advances a polynomial
recurrence. All rounding is directed and the original signed comparison
is recovered, including negative curvature and both exterior indices.
-/

open Finset BinaryCertificate
open Swarm.BBFM7.CentralExactCertificate
open Swarm.BBFM7.PackedCentralSource
open Swarm.BBFM7.CentralSourceEnvelope
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open scoped BigOperators

namespace Swarm.BBFM7.DyadicRetilt

structure Box where
  lo : ℕ
  hi : ℕ
  e : ℕ

def zeroBox : Box := ⟨0,0,0⟩

def ceilDiv (x b : ℕ) : ℕ :=
  x/b + if x%b = 0 then 0 else 1

theorem division_bounds (x b : ℕ) (hb : 0 < b) :
    (x/b)*b ≤ x ∧ x ≤ ceilDiv x b*b := by
  have hd := Nat.mod_add_div x b
  rw [Nat.mul_comm b (x/b)] at hd
  have hm := Nat.mod_lt x hb
  constructor
  · omega
  · unfold ceilDiv
    by_cases h : x%b = 0
    · rw [ite_eq_left h, Nat.add_zero]
      omega
    · rw [ite_eq_right h, Nat.add_mul, Nat.one_mul]
      omega

def trim (x : ℕ) : Box :=
  let e := Nat.log2 x - 63
  let b := 2^e
  ⟨x/b, ceilDiv x b, e⟩

def Encloses (v : Box) (x : ℕ) : Prop :=
  v.lo*2^v.e ≤ x ∧ x ≤ v.hi*2^v.e

theorem trim_sound (x : ℕ) : Encloses (trim x) x := by
  exact division_bounds x (2^(Nat.log2 x-63)) (by positivity)

def timesShift (a b : Box) (s : ℕ) : Box :=
  ⟨a.lo*b.lo, a.hi*b.hi, a.e+b.e+s⟩

theorem timesShift_sound (a b : Box) (x y s : ℕ)
    (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (timesShift a b s) (x*y*2^s) := by
  rcases ha with ⟨hal,hau⟩
  rcases hb with ⟨hbl,hbu⟩
  constructor
  · calc
      (timesShift a b s).lo*2^(timesShift a b s).e =
          (a.lo*2^a.e)*(b.lo*2^b.e)*2^s := by
        simp only [timesShift, pow_add]
        ring
      _ ≤ x*y*2^s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hal hbl)
  · calc
      x*y*2^s ≤ (a.hi*2^a.e)*(b.hi*2^b.e)*2^s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hau hbu)
      _ = (timesShift a b s).hi*2^(timesShift a b s).e := by
        simp only [timesShift, pow_add]
        ring

def align (v : Box) (E : ℕ) : Box :=
  ⟨v.lo/2^(E-v.e), ceilDiv v.hi (2^(E-v.e)), E⟩

theorem align_sound (v : Box) (x E : ℕ) (hv : Encloses v x)
    (he : v.e ≤ E) : Encloses (align v E) x := by
  have hp : (2:ℕ)^E = 2^(E-v.e)*2^v.e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  obtain ⟨hl,_⟩ := division_bounds v.lo (2^(E-v.e)) (by positivity)
  obtain ⟨_,hu⟩ := division_bounds v.hi (2^(E-v.e)) (by positivity)
  constructor
  · change v.lo/2^(E-v.e)*2^E ≤ x
    rw [hp, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hl).trans hv.1
  · change x ≤ ceilDiv v.hi (2^(E-v.e))*2^E
    rw [hp, ← Nat.mul_assoc]
    exact hv.2.trans (Nat.mul_le_mul_right _ hu)

def tabulate (D : ℕ) (f : ℕ → Box) : Array Box :=
  Array.ofFn (fun i : Fin (D+1) => f i.val)

def read (xs : Array Box) (j : ℕ) : Box := xs[j]?.getD zeroBox

theorem read_tabulate (D : ℕ) (f : ℕ → Box) (j : ℕ)
    (hj : j ≤ D) : read (tabulate D f) j = f j := by
  rw [read, tabulate, Array.getElem?_ofFn]
  split
  · rfl
  · omega

/-- Memoized protected packed recurrence (verified step invariant from #294).
The fallback makes equality literal also outside the coarse-row range. -/
def cached (b : ℕ) : ℕ → List LazyExactPacked.Entry
  | 0 => LazyExactPacked.initial 10
  | q+1 => LazyExactPacked.step b q (cached b q)

theorem cached_length (b q : ℕ) : (cached b q).length = 10 := by
  induction q with
  | zero => exact LazyExactPacked.initial_length 10
  | succ q ih =>
    rw [cached, LazyExactPacked.step_length, ih]

theorem cached_rep (b q : ℕ) (hq : q < 1024) :
    LazyExactPacked.CacheRep b q (cached b q) := by
  induction q with
  | zero => exact LazyExactPacked.initial_rep b 10
  | succ q ih =>
    have hcap : q+1 < 2^(cached b q).length := by
      rw [cached_length]
      exact hq
    exact LazyExactPacked.step_rep b q _ (ih (by omega)) hcap

def fastEven (q b : ℕ) : ℕ :=
  if q < 1024 then ((cached b q).headD LazyExactPacked.entryInit).value
  else packedEven q b

theorem fastEven_eq (q b : ℕ) : fastEven q b = packedEven q b := by
  unfold fastEven
  split
  · exact LazyExactPacked.head_value b q _ (cached_rep b q (by assumption))
  · rfl

def fastPrefix (a : ℕ) : ℕ → ℕ → ℕ
  | 0,b => fastEven a b
  | d+1,b => LazyExactPacked.jumpApply (b^2)
      (padicValNat 2 (a+d+1)+1) (fastPrefix a d b)

theorem fastPrefix_eq (a d b : ℕ) :
    fastPrefix a d b = packedPrefix a d b := by
  induction d with
  | zero => exact fastEven_eq a b
  | succ d ih =>
    rw [fastPrefix, LazyExactPacked.jumpApply_packed, ih, packedPrefix]

/-- Decode a single unweighted source word, then share its dyadic boxes
among all tilts of this prefix. No external digits are accepted. -/
def sourceBoxes (a d : ℕ) : Array Box :=
  let b := fastPrefix a d 1 + 1
  let v := fastPrefix a d b
  tabulate (prefixDegree a d) (fun j => trim (v/b^j%b))

theorem sourceBoxes_at (a d j : ℕ) (hj : j ≤ prefixDegree a d) :
    read (sourceBoxes a d) j = trim (packedCoeff a d j) := by
  unfold sourceBoxes
  rw [read_tabulate _ _ _ hj]
  simp only [fastPrefix_eq, packedCoeff, packedBase]

def products (D : ℕ) (cs : Array Box) (n : ℕ) : Array Box :=
  let ps := tabulate D (fun j => trim (n^j))
  tabulate D (fun j => timesShift (read cs j) (read ps j) (12*(D-j)))

theorem product_at (D : ℕ) (cs : Array Box) (c : ℕ → ℕ) (n j : ℕ)
    (hc : ∀ k ≤ D, Encloses (read cs k) (c k)) (hj : j ≤ D) :
    Encloses (read (products D cs n) j) (c j*n^j*2^(12*(D-j))) := by
  unfold products
  rw [read_tabulate _ _ _ hj, read_tabulate _ _ _ hj]
  exact timesShift_sound _ _ _ _ _ (hc j hj) (trim_sound _)

def commonExponent (D : ℕ) (ps : Array Box) : ℕ :=
  (Finset.range (D+1)).sup (fun j => (read ps j).e)

theorem exponent_le (D : ℕ) (ps : Array Box) (j : ℕ) (hj : j ≤ D) :
    (read ps j).e ≤ commonExponent D ps := by
  unfold commonExponent
  exact Finset.le_sup (f := fun k => (read ps k).e)
    (Finset.mem_range.mpr (by omega))

def aligned (D : ℕ) (ps : Array Box) (E : ℕ) : Array Box :=
  tabulate D (fun j => align (read ps j) E)

def lower (D : ℕ) (xs : Array Box) (j : ℤ) : ℤ :=
  if 0 ≤ j ∧ j ≤ (D:ℤ) then ((read xs j.toNat).lo : ℤ) else 0

def upper (D : ℕ) (xs : Array Box) (j : ℤ) : ℤ :=
  if 0 ≤ j ∧ j ≤ (D:ℤ) then ((read xs j.toNat).hi : ℤ) else 0

theorem aligned_bounds (D : ℕ) (cs : Array Box) (c : ℕ → ℕ) (n : ℕ)
    (hc : ∀ k ≤ D, Encloses (read cs k) (c k)) (j : ℤ) :
    let ps := products D cs n
    let E := commonExponent D ps
    let xs := aligned D ps E
    (2:ℤ)^E * lower D xs j ≤ tiltWeight c D n 4096 j ∧
      tiltWeight c D n 4096 j ≤ (2:ℤ)^E * upper D xs j := by
  dsimp only
  generalize hps : products D cs n = ps
  let E := commonExponent D ps
  by_cases hj : 0 ≤ j ∧ j ≤ (D:ℤ)
  · have hnat : j.toNat ≤ D := by omega
    have hp := product_at D cs c n j.toNat hc hnat
    rw [hps] at hp
    have ha := align_sound (read ps j.toNat) _ E hp (exponent_le D ps _ hnat)
    have hv : read (aligned D ps E) j.toNat = align (read ps j.toNat) E :=
      read_tabulate _ _ _ hnat
    unfold lower upper tiltWeight
    rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, hv]
    have hpow : ((4096:ℕ):ℤ)^(D-j.toNat) = (2:ℤ)^(12*(D-j.toNat)) := by
      rw [pow_mul]
      norm_num
    rw [hpow]
    obtain ⟨hl,hu⟩ := ha
    change (read ps j.toNat).lo / 2^(E-(read ps j.toNat).e)*2^E ≤
      c j.toNat*n^j.toNat*2^(12*(D-j.toNat)) at hl
    change c j.toNat*n^j.toNat*2^(12*(D-j.toNat)) ≤
      ceilDiv (read ps j.toNat).hi (2^(E-(read ps j.toNat).e))*2^E at hu
    constructor
    · have hlZ : (( (read ps j.toNat).lo / 2^(E-(read ps j.toNat).e) : ℕ):ℤ)*2^E ≤
          (c j.toNat:ℤ)*(n:ℤ)^j.toNat*2^(12*(D-j.toNat)) := by exact_mod_cast hl
      simp only [align]
      nlinarith only [hlZ]
    · have huZ : (c j.toNat:ℤ)*(n:ℤ)^j.toNat*2^(12*(D-j.toNat)) ≤
          (ceilDiv (read ps j.toNat).hi (2^(E-(read ps j.toNat).e)):ℤ)*2^E := by exact_mod_cast hu
      simp only [align]
      nlinarith only [huZ]
  · simp [lower, upper, tiltWeight, hj]

/-- The signed mass term must choose the upper endpoint for positive
quadratics and the lower endpoint for negative quadratics. -/
theorem signed_payment (s t K L U T a b c l u v : ℤ)
    (hs : 0 ≤ s) (hK : 0 < K)
    (hL : K*L ≤ T) (hU : T ≤ K*U)
    (ha : K*a ≤ l) (hb : u ≤ K*b) (hc : v ≤ K*c)
    (h : t*(if 0 ≤ t then U else L) ≤ s*(2*a-b-c)) :
    t*T ≤ s*(2*l-u-v) := by
  have hmass : t*T ≤ K*(t*(if 0 ≤ t then U else L)) := by
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht]
      calc
        t*T ≤ t*(K*U) := mul_le_mul_of_nonneg_left hU ht
        _ = _ := by ring
    · rw [ite_eq_right ht]
      calc
        t*T ≤ t*(K*L) := mul_le_mul_of_nonpos_left hL (by omega)
        _ = _ := by ring
  have hcurv : K*(2*a-b-c) ≤ 2*l-u-v := by
    linarith only [ha,hb,hc]
  calc
    t*T ≤ K*(t*(if 0 ≤ t then U else L)) := hmass
    _ ≤ K*(s*(2*a-b-c)) := mul_le_mul_of_nonneg_left h hK.le
    _ = s*(K*(2*a-b-c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcurv hs

def roundedCheck (D : ℕ) (xs : Array Box) (S B R2 xi : ℤ) : Bool :=
  let L := lower D xs
  let U := upper D xs
  let ml := mass D L
  let mu := mass D U
  decide (0 < S ∧ 0 < B ∧ 0 < ml ∧ 0 ≤ xi ∧ xi ≤ (D:ℤ)) &&
    (List.range (D+3)).all (fun i =>
      let j := (i:ℤ)-1
      let t := B*(R2-(j-xi)^2)
      decide (t*(if 0 ≤ t then mu else ml) ≤
        S*(2*L j-U (j-1)-U (j+1))))

theorem roundedCheck_sound (D : ℕ) (xs : Array Box) (w : ℤ → ℤ)
    (S B R2 xi K : ℤ) (hK : 0 < K)
    (hb : ∀ j, K*lower D xs j ≤ w j ∧ w j ≤ K*upper D xs j)
    (h : roundedCheck D xs S B R2 xi = true) :
    checkWeights D w S B R2 xi = true := by
  let L := lower D xs
  let U := upper D xs
  have hml : K*mass D L ≤ mass D w := by
    unfold mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hb (i:ℤ)).1)
  have hmu : mass D w ≤ K*mass D U := by
    unfold mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hb (i:ℤ)).2)
  unfold roundedCheck at h
  dsimp only at h
  obtain ⟨hp,hchecks⟩ := Bool.and_eq_true_iff.mp h
  have hmeta : 0 < S ∧ 0 < B ∧ 0 < mass D L ∧
      0 ≤ xi ∧ xi ≤ (D:ℤ) := of_decide_eq_true hp
  rcases hmeta with ⟨hs,hB,hm,hxi,hxi'⟩
  have hT : 0 < mass D w := (mul_pos hK hm).trans_le hml
  unfold checkWeights
  apply decide_eq_true
  refine ⟨hs,hB,hT,hxi,hxi',?_⟩
  intro i hi
  have hg := List.all_eq_true.mp hchecks i
    (List.mem_range.mpr (Finset.mem_range.mp hi))
  let j : ℤ := (i:ℤ)-1
  let t : ℤ := B*(R2-(j-xi)^2)
  have hguard : t*(if 0 ≤ t then mass D U else mass D L) ≤
      S*(2*L j-U (j-1)-U (j+1)) := of_decide_eq_true hg
  exact signed_payment S t K (mass D L) (mass D U) (mass D w)
    (L j) (U (j-1)) (U (j+1)) (w j) (w (j-1)) (w (j+1))
    hs.le hK hml hmu (hb j).1 (hb (j-1)).2 (hb (j+1)).2 hguard

def cachedCheck (D : ℕ) (cs : Array Box) (n B R2 xi : ℕ) : Bool :=
  let ps := products D cs n
  let E := commonExponent D ps
  roundedCheck D (aligned D ps E) (2^60) B R2 xi

theorem cachedCheck_sound (D : ℕ) (cs : Array Box) (c : ℕ → ℕ)
    (n B R2 xi : ℕ) (hc : ∀ k ≤ D, Encloses (read cs k) (c k))
    (h : cachedCheck D cs n B R2 xi = true) :
    checkWeights D (tiltWeight c D n 4096) (2^60) B R2 xi = true := by
  exact roundedCheck_sound D _ _ _ _ _ _
    ((2:ℤ)^commonExponent D (products D cs n)) (by positivity)
    (aligned_bounds D cs c n hc) h

def prefixBlock (M i : ℕ) (ws : List Witness) : Bool :=
  let d := 32-i
  let a := M-d
  let D := prefixDegree a d
  let cs := sourceBoxes a d
  ws.all (fun w => cachedCheck D cs w.n w.B w.R2 (w.modeAt i))

theorem prefixBlock_sound (M i : ℕ) (ws : List Witness)
    (h : prefixBlock M i ws = true) (w : Witness) (hw : w ∈ ws) :
    referenceCheck (M-(32-i)) (32-i) w.n w.B w.R2 (w.modeAt i) = true := by
  let d := 32-i
  let a := M-d
  let D := prefixDegree a d
  have hcheck := List.all_eq_true.mp h w hw
  have hc (k : ℕ) (hk : k ≤ D) : Encloses (read (sourceBoxes a d) k)
      (packedCoeff a d k) := by
    rw [sourceBoxes_at _ _ _ hk]
    exact trim_sound _
  exact cachedCheck_sound D (sourceBoxes a d) (packedCoeff a d)
    w.n w.B w.R2 (w.modeAt i) hc hcheck

def rowReplay (M : ℕ) (ws : List Witness) : Bool :=
  (List.range 33).all (fun i => prefixBlock M i ws)

theorem rowReplay_sound (M : ℕ) (ws : List Witness)
    (h : rowReplay M ws = true) : replayCheck M ws = true := by
  unfold replayCheck
  apply decide_eq_true
  intro i j
  have hw : atWitness ws i.val ∈ ws := by
    rw [atWitness, List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_mem i.isLt
  have hp := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  exact prefixBlock_sound M j.val ws hp _ hw

def fullRetiltReplay : Bool :=
  (List.range 256).all (fun i =>
    rowReplay (256+i) (CentralConcreteBand.concreteRow (256+i)))

theorem fullRetiltReplay_sound (h : fullRetiltReplay = true) :
    CentralConcreteBand.fullReplay = true := by
  unfold CentralConcreteBand.fullReplay
  apply List.all_eq_true.mpr
  intro i hi
  exact rowReplay_sound _ _ (List.all_eq_true.mp h i hi)

end Swarm.BBFM7.DyadicRetilt

#print axioms Swarm.BBFM7.DyadicRetilt.fullRetiltReplay_sound
