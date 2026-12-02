import Swarm.Contributions.BBFM7RationalTrig
import Swarm.Contributions.BBFM7RationalArctan
import Mathlib.Data.Nat.Sqrt

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false


/-! Composable rational phase boxes for #160, rather than isolated elementary
function witnesses. All division guards and square-root certificates are
rational comparisons. -/

namespace Swarm.BBFM7.RationalInterval

def sqrtFloor (p : ℕ) (q : ℚ) : ℕ :=
  Nat.sqrt (⌊q*(2:ℚ)^(2*p)⌋ : ℤ).toNat

def sqrtCandidate (p : ℕ) (a : Box) : Box :=
  ⟨(sqrtFloor p a.lo:ℚ)/2^p, ((sqrtFloor p a.hi:ℚ)+1)/2^p⟩

def atanBox (p n : ℕ) (a : Box) : Box :=
  hull (atanPoint p n a.lo) (atanPoint p n a.hi)

def logBox (p n : ℕ) (kl ku : ℤ) (a : Box) : Box :=
  hull (logPoint p n kl a.lo) (logPoint p n ku a.hi)

def expBox (p n k : ℕ) (a : Box) : Box :=
  hull (expPoint p n k a.lo) (expPoint p n k a.hi)

def divBox (a b : Box) : Box := mul a (reciprocal b)

theorem divBox_sound {a b : Box} {x y : ℝ} (ha : Contains a x) (hb : Contains b y)
    (hp : 0 < b.lo) : Contains (divBox a b) (x/y) := by
  simpa [divBox, div_eq_mul_inv, one_div] using mul_sound ha (reciprocal_sound hb hp)

def plusOne (a : Box) : Box := add (point 1) a
def minusFromOne (a : Box) : Box := sub (point 1) a

theorem plusOne_sound {a : Box} {x : ℝ} (h : Contains a x) :
    Contains (plusOne a) (1+x) := by
  simpa [plusOne] using add_sound (point_sound (1:ℚ)) h

theorem minusFromOne_sound {a : Box} {x : ℝ} (h : Contains a x) :
    Contains (minusFromOne a) (1-x) := by
  simpa [minusFromOne] using sub_sound (point_sound (1:ℚ)) h

def phaseDen (z c : Box) : Box := plusOne (mul z c)
def phaseArg (z c s : Box) : Box := divBox (mul z s) (phaseDen z c)
def phaseAngle (p n : ℕ) (z c s : Box) : Box := atanBox p n (phaseArg z c s)

theorem phaseAngle_sound (p n : ℕ) (z c s : Box) (Z X : ℝ)
    (hz : Contains z Z) (hc : Contains c (Real.cos X))
    (hs : Contains s (Real.sin X)) (hd : 0 < (phaseDen z c).lo) :
    Contains (phaseAngle p n z c s)
      (Real.arctan (Z*Real.sin X/(1+Z*Real.cos X))) := by
  exact atanBox_sound p n _ _ (divBox_sound (mul_sound hz hs)
    (plusOne_sound (mul_sound hz hc)) hd)

def logistic (z : Box) : Box := divBox z (plusOne z)

theorem logistic_sound (z : Box) (Z : ℝ) (hz : Contains z Z)
    (hp : 0 < (plusOne z).lo) :
    Contains (logistic z) (Z/(1+Z)) :=
  divBox_sound hz (plusOne_sound hz) hp

/-- Cancellation-safe squared modulus formula. At an alias frequency
the (1-z)^2 lower contribution is retained rather than subtracting
two close interval endpoints. -/
def modulusBox (z c : Box) : Box :=
  let a := minusFromOne z
  let b := plusOne z
  divBox (add (mul a a) (mul (mul (point 2) z) (plusOne c))) (mul b b)

theorem modulusBox_sound (z c : Box) (Z X : ℝ)
    (hz : Contains z Z) (hc : Contains c (Real.cos X))
    (hZ : 0 < 1+Z) (hd : 0 < (mul (plusOne z) (plusOne z)).lo) :
    Contains (modulusBox z c)
      (1-4*(Z/(1+Z))*(1-Z/(1+Z))*Real.sin (X/2)^2) := by
  have ha := minusFromOne_sound hz
  have hb := plusOne_sound hz
  have h2 := mul_sound (mul_sound (point_sound (2:ℚ)) hz) (plusOne_sound hc)
  have h := divBox_sound (add_sound (mul_sound ha ha) h2) (mul_sound hb hb) hd
  have hcos : Real.cos X = 1-2*Real.sin (X/2)^2 := by
    calc
      _ = Real.cos (2*(X/2)) := congrArg Real.cos (by ring)
      _ = _ := Real.cos_two_mul_eq_one_sub _
  have he : ((1-Z)*(1-Z)+(2:ℝ)*Z*(1+Real.cos X))/((1+Z)*(1+Z)) =
      1-4*(Z/(1+Z))*(1-Z/(1+Z))*Real.sin (X/2)^2 := by
    rw [hcos]
    field_simp [hZ.ne'] <;> ring
  norm_num at h
  change Contains (modulusBox z c)
      (((1-Z)*(1-Z)+(2:ℝ)*Z*(1+Real.cos X))/((1+Z)*(1+Z))) at h
  rwa [he] at h

/-- Rational evaluation of every elementary field used by the #160
modulus-phase data() function. The two stride frequencies are X and 2X. -/
structure PhaseBoxes where
  alpha : Box
  carry : Box
  logOne : Box
  logTwo : Box
  ratio : Box
  deriving Repr

structure LogScales where
  lowerOne : ℤ
  upperOne : ℤ
  lowerTwo : ℤ
  upperTwo : ℤ
  deriving Repr

def phaseBoxes (p n : ℕ) (sc : LogScales) (z x c s c2 s2 : Box) : PhaseBoxes :=
  let z2 := mul z z
  let g := phaseAngle p n z c s
  let g2 := phaseAngle p n z2 c2 s2
  let pr := logistic z
  let m1 := modulusBox z c
  let m2 := modulusBox z2 c2
  let v := mul pr (minusFromOne pr)
  let r := minusFromOne (mul (point 2) v)
  ⟨sub (mul pr x) g, sub (mul (point 2) g) g2,
    logBox p n sc.lowerOne sc.upperOne m1,
    mul (point (1/2)) (logBox p n sc.lowerTwo sc.upperTwo m2),
    divBox (mul r (sqrtCandidate p m2)) m1⟩

/-- All domain checks are executable rational predicates. No real-number
positivity of an approximate interval is assumed. -/
def phaseCheck (p : ℕ) (z c c2 : Box) : Bool :=
  let z2 := mul z z
  let m1 := modulusBox z c
  let m2 := modulusBox z2 c2
  decide (0 < (plusOne z).lo ∧
    0 < (phaseDen z c).lo ∧ 0 < (phaseDen z2 c2).lo ∧
    0 < (mul (plusOne z) (plusOne z)).lo ∧
    0 < (mul (plusOne z2) (plusOne z2)).lo ∧
    0 < m1.lo ∧ 0 < m2.lo) &&
    sqrtCheck m2 (sqrtCandidate p m2)

/-- Pointwise soundness of the complete literal phase data over a real
continuous box. The two log scales can be arbitrary certificate data. -/
theorem phaseBoxes_sound (p n : ℕ) (sc : LogScales)
    (z x c s c2 s2 : Box) (Z X : ℝ)
    (hz : Contains z Z) (hx : Contains x X)
    (hc : Contains c (Real.cos X)) (hs : Contains s (Real.sin X))
    (hc2 : Contains c2 (Real.cos (2*X))) (hs2 : Contains s2 (Real.sin (2*X)))
    (hZ : 0 ≤ Z) (hcheck : phaseCheck p z c c2 = true) :
    let d := phaseBoxes p n sc z x c s c2 s2
    let pr := Z/(1+Z)
    let pr2 := Z^2/(1+Z^2)
    let g := Real.arctan (Z*Real.sin X/(1+Z*Real.cos X))
    let g2 := Real.arctan (Z^2*Real.sin (2*X)/(1+Z^2*Real.cos (2*X)))
    let m1 := 1-4*pr*(1-pr)*Real.sin (X/2)^2
    let m2 := 1-4*pr2*(1-pr2)*Real.sin X^2
    Contains d.alpha (pr*X-g) ∧
    Contains d.carry (2*g-g2) ∧
    Contains d.logOne (Real.log m1) ∧
    Contains d.logTwo (Real.log m2/2) ∧
    Contains d.ratio ((1-2*(pr*(1-pr)))*Real.sqrt m2/m1) := by
  dsimp only
  unfold phaseCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hp, hd1, hd2, hm1d, hm2d, hm1p, hm2p⟩, hsqrt⟩ := hcheck
  have hz2 : Contains (mul z z) (Z^2) := by simpa [pow_two] using mul_sound hz hz
  have hpr := logistic_sound z Z hz hp
  have hg := phaseAngle_sound p n z c s Z X hz hc hs hd1
  have hg2 := phaseAngle_sound p n (mul z z) c2 s2 (Z^2) (2*X) hz2 hc2 hs2 hd2
  have hm1 := modulusBox_sound z c Z X hz hc (by linarith) hm1d
  have hm2 := modulusBox_sound (mul z z) c2 (Z^2) (2*X) hz2 hc2 (by positivity) hm2d
  have he : 2*X/2 = X := by ring
  rw [he] at hm2
  have hr := minusFromOne_sound (mul_sound (point_sound (2:ℚ))
    (mul_sound hpr (minusFromOne_sound hpr)))
  have hsq := sqrtCheck_sound hm2 hsqrt
  have hl1 := logBox_sound p n sc.lowerOne sc.upperOne _ _ hm1 hm1p
  have hl2 := mul_sound (point_sound (1/2:ℚ))
    (logBox_sound p n sc.lowerTwo sc.upperTwo _ _ hm2 hm2p)
  have halpha := sub_sound (mul_sound hpr hx) hg
  have hcarry := sub_sound (mul_sound (point_sound (2:ℚ)) hg) hg2
  have hratio := divBox_sound (mul_sound hr hsq) hm1 hm1p
  refine ⟨halpha, ?_, hl1, ?_, ?_⟩
  · simpa [phaseBoxes, logBox, divBox] using hcarry
  · simpa [phaseBoxes, logBox, divBox, div_eq_mul_inv, one_div, mul_comm] using hl2
  · simpa [phaseBoxes, logBox, divBox] using hratio

/-- Compute every intermediate input enclosure from the continuous tilt and
frequency boxes; the certificate supplies only the rational scales. -/
def phaseInputs (p n : ℕ) (t beta : Box) : Box × Box × (Box × Box) × (Box × Box) :=
  let z := expBox p n 7 (neg t)
  let x := mul t beta
  (z, x, trigBox p n 10 x, trigBox p n 10 (mul (point 2) x))

def phaseInputCheck (p n : ℕ) (t beta : Box) : Bool :=
  let a := phaseInputs p n t beta
  decide (0 < n ∧ |(neg t).lo/(2:ℚ)^7| ≤ 1 ∧
    |(neg t).hi/(2:ℚ)^7| ≤ 1 ∧
    |middle a.2.1/(2:ℚ)^10| ≤ 1 ∧
    |middle (mul (point 2) a.2.1)/(2:ℚ)^10| ≤ 1) &&
    phaseCheck p a.1 a.2.2.1.1 a.2.2.2.1

def literalPhaseBoxes (p n : ℕ) (sc : LogScales) (t beta : Box) : PhaseBoxes :=
  let a := phaseInputs p n t beta
  phaseBoxes p n sc a.1 a.2.1 a.2.2.1.1 a.2.2.1.2 a.2.2.2.1 a.2.2.2.2

theorem literalPhaseBoxes_sound (p n : ℕ) (sc : LogScales) (t beta : Box)
    (T B : ℝ) (ht : Contains t T) (hb : Contains beta B)
    (hcheck : phaseInputCheck p n t beta = true) :
    let d := literalPhaseBoxes p n sc t beta
    let Z := Real.exp (-T)
    let X := T*B
    let pr := Z/(1+Z)
    let pr2 := Z^2/(1+Z^2)
    let g := Real.arctan (Z*Real.sin X/(1+Z*Real.cos X))
    let g2 := Real.arctan (Z^2*Real.sin (2*X)/(1+Z^2*Real.cos (2*X)))
    let m1 := 1-4*pr*(1-pr)*Real.sin (X/2)^2
    let m2 := 1-4*pr2*(1-pr2)*Real.sin X^2
    Contains d.alpha (pr*X-g) ∧
    Contains d.carry (2*g-g2) ∧
    Contains d.logOne (Real.log m1) ∧
    Contains d.logTwo (Real.log m2/2) ∧
    Contains d.ratio ((1-2*(pr*(1-pr)))*Real.sqrt m2/m1) := by
  unfold phaseInputCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hn, hel, heu, htr, htr2⟩, hd⟩ := hcheck
  let a := phaseInputs p n t beta
  have hz : Contains a.1 (Real.exp (-T)) := expBox_sound p n 7 _ _
    (neg_sound ht) hn hel heu
  have hx : Contains a.2.1 (T*B) := mul_sound ht hb
  have hx2 : Contains (mul (point 2) a.2.1) (2*(T*B)) := by
    simpa using mul_sound (point_sound (2:ℚ)) hx
  obtain ⟨hc, hs⟩ := trigBox_sound p n 10 a.2.1 _ hx hn htr
  obtain ⟨hc2, hs2⟩ := trigBox_sound p n 10 (mul (point 2) a.2.1) _ hx2 hn htr2
  exact phaseBoxes_sound p n sc a.1 a.2.1 a.2.2.1.1 a.2.2.1.2 a.2.2.2.1 a.2.2.2.2
    _ _ hz hx hc hs hc2 hs2 (Real.exp_pos _).le hd

end Swarm.BBFM7.RationalInterval
