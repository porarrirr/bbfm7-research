import Swarm.Contributions.BBFM7ShiftStreamReplay
import Swarm.Contributions.BBFM7StructuralReduction
import Mathlib.Tactic

/-!
Carry-free radix lanes with exact outward dyadic rounding. The intended
finite checker uses 16 lanes of 256 bits. No global scalar rounding-depth
estimate is needed. The local results below are proof candidates for the
packed interval implementation, not an acceptance certificate for the
full finite bridge.
-/

open Polynomial BinaryResearch
namespace Swarm.BBFM7.RadixInterval

def digit (p i x : ℕ) : ℕ := (x / 2^(p*i)) % 2^p

theorem digit_bit (p i x j : ℕ) :
    (digit p i x).testBit j = (decide (j<p) && x.testBit (j+p*i)) := by
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem digit_lt (p i x : ℕ) : digit p i x < 2^p :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem digit_cons_zero (p a x : ℕ) (ha : a < 2^p) :
    digit p 0 (2^p*x+a) = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_bit, Nat.mul_zero, Nat.add_zero,
    Nat.testBit_two_pow_mul_add x ha]
  by_cases hj : j < p
  · simp [hj]
  · have hpa : 2^p ≤ (2:ℕ)^j :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp [hj, Nat.testBit_lt_two_pow (ha.trans_le hpa)]

theorem digit_cons_succ (p a x i : ℕ) (ha : a < 2^p) :
    digit p (i+1) (2^p*x+a) = digit p i x := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_bit, Nat.mul_succ, Nat.testBit_two_pow_mul_add x ha]
  rw [if_neg (by omega : ¬ j+(p*i+p)<p),
    show j+(p*i+p)-p=j+p*i by omega]

theorem decompose (p x : ℕ) :
    2^p*(x/2^p)+digit p 0 x=x := by
  simpa [digit, Nat.add_comm] using Nat.mod_add_div x (2^p)

theorem digit_div (p x i : ℕ) :
    digit p i (x/2^p) = digit p (i+1) x := by
  have h := digit_cons_succ p (digit p 0 x) (x/2^p) i (digit_lt p 0 x)
  rw [decompose] at h
  exact h.symm

/-- No carry is allowed at ANY lower lane. Merely bounding the target
lane would be insufficient. -/
theorem digit_add (p x y : ℕ)
    (h : ∀ i, digit p i x + digit p i y < 2^p) (i : ℕ) :
    digit p i (x+y) = digit p i x + digit p i y := by
  induction i generalizing x y with
  | zero =>
    have hx := decompose p x
    have hy := decompose p y
    have he : x+y=2^p*(x/2^p+y/2^p)+(digit p 0 x+digit p 0 y) := by
      rw [Nat.mul_add]
      omega
    rw [he, digit_cons_zero _ _ _ (h 0)]
  | succ i ih =>
    have hx := decompose p x
    have hy := decompose p y
    have he : x+y=2^p*(x/2^p+y/2^p)+(digit p 0 x+digit p 0 y) := by
      rw [Nat.mul_add]
      omega
    rw [he, digit_cons_succ _ _ _ _ (h 0)]
    rw [ih _ _ (fun j => by simpa only [digit_div] using h (j+1))]
    simp only [digit_div]

theorem digit_mul_scalar (p x c : ℕ)
    (h : ∀ i, c*digit p i x < 2^p) (i : ℕ) :
    digit p i (c*x) = c*digit p i x := by
  induction i generalizing x with
  | zero =>
    have he : c*x=2^p*(c*(x/2^p))+c*digit p 0 x := by
      calc
        c*x=c*(2^p*(x/2^p)+digit p 0 x) := by rw [decompose]
        _=_ := by ring
    rw [he, digit_cons_zero _ _ _ (h 0)]
  | succ i ih =>
    have he : c*x=2^p*(c*(x/2^p))+c*digit p 0 x := by
      calc
        c*x=c*(2^p*(x/2^p)+digit p 0 x) := by rw [decompose]
        _=_ := by ring
    rw [he, digit_cons_succ _ _ _ _ (h 0)]
    rw [ih _ (fun j => by simpa only [digit_div] using h (j+1))]
    simp only [digit_div]

/-- Repeated low-bit mask. Its length is the number of packed lanes,
NOT the number of bits in the polynomial coefficients. -/
def laneMask (p t : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => 2^p*laneMask p t b+(2^t-1)

theorem digit_laneMask (p t b i : ℕ) (ht : t≤p) :
    digit p i (laneMask p t b) = if i<b then 2^t-1 else 0 := by
  have hp : (2:ℕ)^t≤2^p := Nat.pow_le_pow_right (by decide) ht
  have hz : 0< (2:ℕ)^p := Nat.two_pow_pos _
  have hs : (2:ℕ)^t-1<2^p := by omega
  induction b generalizing i with
  | zero => simp [laneMask, digit]
  | succ b ih =>
    cases i with
    | zero =>
      rw [laneMask, digit_cons_zero _ _ _ hs]
      simp
    | succ i =>
      rw [laneMask, digit_cons_succ _ _ _ _ hs, ih]
      simp

theorem laneMask_bit (p t b i j : ℕ) (ht : t≤p) (hi : i<b) (hj : j<p) :
    (laneMask p t b).testBit (j+p*i) = decide (j<t) := by
  have h := congrArg (fun x : ℕ => x.testBit j) (digit_laneMask p t b i ht)
  rw [if_pos hi, digit_bit, Nat.testBit_two_pow_sub_one] at h
  simpa [hj] using h

/-- One mask check certifies every lane bound, including all lanes
above the finite word. -/
def fits (p b t x : ℕ) : Bool :=
  decide (x < 2^(p*b)) &&
    ((x &&& (laneMask p p b ^^^ laneMask p t b)) == 0)

theorem fits_sound (p b t x : ℕ) (ht : t≤p)
    (h : fits p b t x = true) (i : ℕ) : digit p i x < 2^t := by
  have hs := Bool.and_eq_true_iff.mp h
  have hw : x<2^(p*b) := of_decide_eq_true hs.1
  have hm : x &&& (laneMask p p b ^^^ laneMask p t b)=0 := by
    simpa using hs.2
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [digit_bit]
  by_cases hjp : j<p
  · by_cases hi : i<b
    · have hmask :
          (laneMask p p b ^^^ laneMask p t b).testBit (j+p*i)=true := by
        rw [Nat.testBit_xor, laneMask_bit p p b i j le_rfl hi hjp,
          laneMask_bit p t b i j ht hi hjp]
        simp [hjp, show ¬ j<t by omega]
      have hb := congrArg (fun a : ℕ => a.testBit (j+p*i)) hm
      rw [Nat.testBit_and, hmask, Nat.zero_testBit] at hb
      simpa [hjp] using hb
    · have hp : p*b ≤ p*i := Nat.mul_le_mul_left p (by omega)
      have hx : x<2^(j+p*i) := hw.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hjp, Nat.testBit_lt_two_pow hx]
  · simp [hjp]

/-- One integer shift followed by one mask, not b scalar divisions. -/
def floorPacked (p b s x : ℕ) : ℕ :=
  (x >>> s) &&& laneMask p (p-s) b

theorem digit_floorPacked (p b s x i : ℕ) (hi : i<b) :
    digit p i (floorPacked p b s x) = digit p i x / 2^s := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [floorPacked, Nat.testBit_div_two_pow, digit_bit,
    Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hjp : j<p
  · rw [laneMask_bit p (p-s) b i j (Nat.sub_le _ _) hi hjp]
    by_cases hjs : j+s<p
    · have ht : j<p-s := by omega
      simp [hjp, ht, hjs, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    · have ht : ¬ j<p-s := by omega
      simp [hjp, ht, hjs]
  · have hjs : ¬ j+s<p := by omega
    simp [hjp, hjs]

/-- Clamp the ceiling divisor to keep the addition carry free. When the
true scale increase exceeds t, the larger final power of two only
widens the upper enclosure. -/
def ceilPacked (p b s x : ℕ) : ℕ :=
  let t := min s (p-2)
  floorPacked p b t (x+laneMask p t b)

theorem digit_ceilPacked (p b s x i : ℕ) (hp : 2≤p) (hi : i<b)
    (hx : fits p b (p-1) x = true) :
    digit p i (ceilPacked p b s x) =
      (digit p i x+(2^(min s (p-2))-1))/2^(min s (p-2)) := by
  let t := min s (p-2)
  have ht : t≤p-1 := by dsimp [t]; omega
  have hpow : (2:ℕ)^t ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide) ht
  have hp2 : (2:ℕ)^p=2^(p-1)*2 := by
    conv_lhs => rw [show p=(p-1)+1 by omega]
    rw [pow_succ]
  have hn : ∀ j, digit p j x+digit p j (laneMask p t b)<2^p := by
    intro j
    have h1 := fits_sound p b (p-1) x (by omega) hx j
    rw [digit_laneMask p t b j (by omega)]
    split <;> omega
  change digit p i (floorPacked p b t (x+laneMask p t b)) = _
  rw [digit_floorPacked _ _ _ _ _ hi, digit_add _ _ _ hn,
    digit_laneMask p t b i (by omega), if_pos hi]

theorem ceil_ge (x s : ℕ) : x ≤ ((x+(2^s-1))/2^s)*2^s := by
  have hp : 0<(2:ℕ)^s := Nat.two_pow_pos _
  have h := Nat.mod_add_div (x+(2^s-1)) (2^s)
  have hr := Nat.mod_lt (x+(2^s-1)) hp
  rw [Nat.mul_comm (2^s)] at h
  omega

/-- A slice may cross a source word boundary only by being expressed as
two disjoint slices. No shift wraps a lane or an array index. -/
def slicePacked (p off len dst x : ℕ) : ℕ :=
  ((x >>> (p*off)) % 2^(p*len)) <<< (p*dst)

theorem digit_slicePacked (p off len dst x i : ℕ) :
    digit p i (slicePacked p off len dst x) =
      if dst≤i ∧ i<dst+len then digit p (off+(i-dst)) x else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<p
  · by_cases hd : dst≤i
    · have he : p*i=p*(i-dst)+p*dst := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hd]
      have hle : p*dst≤j+p*i := by omega
      have hsub : j+p*i-p*dst=j+p*(i-dst) := by omega
      simp only [slicePacked, digit_bit, Nat.testBit_shiftLeft,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj, decide_true,
        Bool.true_and, hle, hsub]
      by_cases hi : i<dst+len
      · have hprod : p*(i-dst+1)≤p*len :=
          Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hprod
        have hlt : j+p*(i-dst)<p*len := by omega
        have hix : p*off+(j+p*(i-dst))=j+p*(off+(i-dst)) := by ring
        simp [hd, hi, hlt, hix, digit_bit, hj]
      · have hprod : p*len≤p*(i-dst) := Nat.mul_le_mul_left p (by omega)
        have hlt : ¬ j+p*(i-dst)<p*len := by omega
        simp [hd, hi, hlt]
    · have hprod : p*(i+1)≤p*dst := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hprod
      have hlt : ¬ p*dst≤j+p*i := by omega
      simp [slicePacked, digit_bit, Nat.testBit_shiftLeft, hd, hlt]
  · split <;> simp [digit_bit, hj]

structure Block where
  lo : ℕ
  hi : ℕ
  e : ℕ

def Block.Encloses (x : Block) (p i : ℕ) (a : ℤ) : Prop :=
  ((digit p i x.lo * 2^x.e : ℕ) : ℤ) ≤ a ∧
    a ≤ ((digit p i x.hi * 2^x.e : ℕ) : ℤ)

def Block.zero : Block := ⟨0,0,0⟩

def Block.slice (x : Block) (p off len dst : ℕ) : Block :=
  ⟨slicePacked p off len dst x.lo, slicePacked p off len dst x.hi, x.e⟩

theorem Block.slice_sound (x : Block) (p off len dst i : ℕ) (f : ℕ → ℤ)
    (h : ∀ j, x.Encloses p j (f j)) :
    (x.slice p off len dst).Encloses p i
      (if dst≤i ∧ i<dst+len then f (off+(i-dst)) else 0) := by
  by_cases hi : dst≤i ∧ i<dst+len
  · simpa [Block.slice, Block.Encloses, digit_slicePacked, hi] using h (off+(i-dst))
  · simp [Block.slice, Block.Encloses, digit_slicePacked, hi]

def Block.raise (x : Block) (p b s : ℕ) : Block :=
  ⟨floorPacked p b s x.lo, ceilPacked p b s x.hi, x.e+s⟩

theorem Block.raise_sound (x : Block) (p b s i : ℕ) (a : ℤ)
    (hp : 2≤p) (hi : i<b) (hx : fits p b (p-1) x.hi = true)
    (h : x.Encloses p i a) : (x.raise p b s).Encloses p i a := by
  let t := min s (p-2)
  have hl : (digit p i x.lo / 2^s)*2^(x.e+s) ≤ digit p i x.lo*2^x.e := by
    calc
      _=((digit p i x.lo / 2^s)*2^s)*2^x.e := by rw [pow_add]; ring
      _≤_ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hu : digit p i x.hi*2^x.e ≤
      ((digit p i x.hi+(2^t-1))/2^t)*2^(x.e+s) := by
    calc
      _≤(((digit p i x.hi+(2^t-1))/2^t)*2^t)*2^x.e :=
        Nat.mul_le_mul_right _ (ceil_ge _ _)
      _=((digit p i x.hi+(2^t-1))/2^t)*2^(x.e+t) := by rw [pow_add]; ring
      _≤_ := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega))
  unfold Block.Encloses Block.raise
  dsimp only
  rw [digit_floorPacked _ _ _ _ _ hi, digit_ceilPacked _ _ _ _ _ hp hi hx]
  have hlz : (((digit p i x.lo / 2^s)*2^(x.e+s) : ℕ):ℤ) ≤
      ((digit p i x.lo*2^x.e : ℕ):ℤ) := by exact_mod_cast hl
  have huz : ((digit p i x.hi*2^x.e : ℕ):ℤ) ≤
      ((((digit p i x.hi+(2^t-1))/2^t)*2^(x.e+s) : ℕ):ℤ) := by exact_mod_cast hu
  exact ⟨hlz.trans h.1, h.2.trans huz⟩

def Block.addSame (x y : Block) : Block := ⟨x.lo+y.lo,x.hi+y.hi,x.e⟩

theorem Block.addSame_sound (x y : Block) (p b i : ℕ) (a c : ℤ)
    (hp : 1≤p) (he : x.e=y.e)
    (hxlo : fits p b (p-1) x.lo = true) (hxhi : fits p b (p-1) x.hi = true)
    (hylo : fits p b (p-1) y.lo = true) (hyhi : fits p b (p-1) y.hi = true)
    (hx : x.Encloses p i a) (hy : y.Encloses p i c) :
    (x.addSame y).Encloses p i (a+c) := by
  have hp2 : (2:ℕ)^p=2^(p-1)*2 := by
    conv_lhs => rw [show p=(p-1)+1 by omega]
    rw [pow_succ]
  have hnc (u v : ℕ) (hu : fits p b (p-1) u=true)
      (hv : fits p b (p-1) v=true) (j : ℕ) :
      digit p j u+digit p j v<2^p := by
    have h1 := fits_sound p b (p-1) u (by omega) hu j
    have h2 := fits_sound p b (p-1) v (by omega) hv j
    omega
  unfold Block.Encloses Block.addSame
  dsimp only
  rw [digit_add _ _ _ (hnc _ _ hxlo hylo), digit_add _ _ _ (hnc _ _ hxhi hyhi)]
  simp only [Nat.add_mul, Nat.cast_add]
  rw [he]
  rw [Block.Encloses, he] at hx
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Compare bounded-size mantissas after cancelling the common exponent,
rather than constructing the enormous original coefficient products. -/
def scaledLE (x e y f : ℕ) : Bool :=
  if e≤f then decide (x≤y*2^(f-e)) else decide (x*2^(e-f)≤y)

theorem scaledLE_iff (x e y f : ℕ) :
    scaledLE x e y f = true ↔ x*2^e≤y*2^f := by
  by_cases h : e≤f
  · have hf : f=e+(f-e) := by omega
    have hh : y*2^f=(y*2^(f-e))*2^e := by
      conv_lhs => rw [hf]
      rw [pow_add]
      ring
    simp only [scaledLE, if_pos h, decide_eq_true_eq, hh,
      Nat.mul_le_mul_right_iff (Nat.two_pow_pos e)]
  · have he : e=f+(e-f) := by omega
    have hh : x*2^e=(x*2^(e-f))*2^f := by
      conv_lhs => rw [he]
      rw [pow_add]
      ring
    simp only [scaledLE, if_neg h, decide_eq_true_eq, hh,
      Nat.mul_le_mul_right_iff (Nat.two_pow_pos f)]

def checkTriple (p : ℕ) (l a r : Block) (i j k : ℕ) : Bool :=
  scaledLE (digit p i l.hi*digit p k r.hi) (l.e+r.e)
    (digit p j a.lo^2) (2*a.e)

theorem checkTriple_sound (p : ℕ) (l a r : Block) (i j k : ℕ) (L A R : ℤ)
    (hl : l.Encloses p i L) (ha : a.Encloses p j A) (hr : r.Encloses p k R)
    (h : checkTriple p l a r i j k = true) : L*R≤A^2 := by
  have hc := (scaledLE_iff _ _ _ _).mp h
  have hn :
      (digit p i l.hi*2^l.e)*(digit p k r.hi*2^r.e) ≤
        (digit p j a.lo*2^a.e)^2 := by
    calc
      _=(digit p i l.hi*digit p k r.hi)*2^(l.e+r.e) := by rw [pow_add]; ring
      _≤digit p j a.lo^2*2^(2*a.e) := hc
      _=_ := by rw [show 2*a.e=a.e+a.e by omega, pow_add]; ring
  have hz :
      (((digit p i l.hi*2^l.e : ℕ):ℤ))*
        (((digit p k r.hi*2^r.e : ℕ):ℤ)) ≤
        (((digit p j a.lo*2^a.e : ℕ):ℤ))^2 := by exact_mod_cast hn
  have hr0 : 0≤R := (by positivity : 0≤((digit p k r.lo*2^r.e : ℕ):ℤ)).trans hr.1
  have ha0 : 0≤A := (by positivity : 0≤((digit p j a.lo*2^a.e : ℕ):ℤ)).trans ha.1
  calc
    L*R ≤ ((digit p i l.hi*2^l.e : ℕ):ℤ)*
          ((digit p k r.hi*2^r.e : ℕ):ℤ) :=
      mul_le_mul hl.2 hr.2 hr0 (by positivity)
    _≤_ := hz.trans (by
      simp only [pow_two]
      exact mul_le_mul ha.1 ha.1 (by positivity) ha0)

structure PackedRow where
  words : Array Block

def PackedRow.get (s : PackedRow) (j : ℕ) : Block :=
  s.words[j]?.getD Block.zero

def PackedRow.Rep (s : PackedRow) (P : ℤ[X]) : Prop :=
  ∀ k : ℕ, (s.get (k/16)).Encloses 256 (k%16) (P.coeff k)

def PackedRow.checkAt (s : PackedRow) (k : ℕ) : Bool :=
  checkTriple 256 (s.get ((k-1)/16)) (s.get (k/16)) (s.get ((k+1)/16))
    ((k-1)%16) (k%16) ((k+1)%16)

def PackedRow.check (s : PackedRow) (c : ℕ) : Bool :=
  (List.range c).all (fun j => s.checkAt (j+1))

theorem PackedRow.check_sound (s : PackedRow) (m : ℕ) (hm : 3≤m)
    (hrep : s.Rep (numB (2*m)))
    (h : s.check (center (2*m)) = true) (k : ℕ) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  apply Swarm.BBFM7Structural.coefficientLC_of_lower_half
    (numB (2*m)) (center (2*m)) (numB_shape (2*m) (by omega)) _ k hk
  intro j hj hjc
  have hi : j-1<center (2*m) := by omega
  have hh := List.all_eq_true.mp h (j-1) (List.mem_range.mpr hi)
  rw [show j-1+1=j by omega] at hh
  exact checkTriple_sound _ _ _ _ _ _ _ _ _ _
    (hrep (j-1)) (hrep j) (hrep (j+1)) hh

/-- The row-step source identity now transports arbitrary certified
interval mask and carry values by addition. It does not depend on a
global error depth or on the old floating mantissa representation. -/
theorem literal_step_lane (r m k : ℕ) (x y : Block) (i : ℕ)
    (hx : x.Encloses 256 i ((ShiftStream.mask r m * ShiftStream.row r m).coeff k))
    (hy : y.Encloses 256 i
      ((if ShiftStream.carry r m then ShiftStream.row (r+1) (m+1) else 0).coeff k))
    (he : x.e=y.e)
    (hxl : fits 256 16 255 x.lo=true) (hxh : fits 256 16 255 x.hi=true)
    (hyl : fits 256 16 255 y.lo=true) (hyh : fits 256 16 255 y.hi=true) :
    (x.addSame y).Encloses 256 i ((ShiftStream.row r (m+1)).coeff k) := by
  rw [ShiftStream.row_step r m, coeff_add]
  exact Block.addSame_sound x y 256 16 i _ _ (by decide) he hxl hxh hyl hyh hx hy

end Swarm.BBFM7.RadixInterval

#print axioms Swarm.BBFM7.RadixInterval.digit_floorPacked
#print axioms Swarm.BBFM7.RadixInterval.Block.raise_sound
#print axioms Swarm.BBFM7.RadixInterval.PackedRow.check_sound
#print axioms Swarm.BBFM7.RadixInterval.literal_step_lane
