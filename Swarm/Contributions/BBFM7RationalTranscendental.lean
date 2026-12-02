import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
Exact rational arithmetic replay for the continuous phase certificates
in PR #160. Transcendental leaves are separate verified inputs (PR #224).
The checker rejects division through zero and inward rounding. No
assumption of independent endpoints or nonnegative intermediate values.
-/
namespace Swarm.BBFM7.RationalPhaseReplay

structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def Contains (b : Box) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def encloses (b a : Box) : Prop := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

instance (b a : Box) : Decidable (encloses b a) :=
  inferInstanceAs (Decidable (b.lo ≤ a.lo ∧ a.hi ≤ b.hi))

theorem contains_of_encloses {b a : Box} {x : ℝ}
    (h : encloses b a) (hx : Contains a x) : Contains b x :=
  ⟨(show (b.lo : ℝ) ≤ (a.lo : ℝ) by exact_mod_cast h.1).trans hx.1,
    hx.2.trans (show (a.hi : ℝ) ≤ (b.hi : ℝ) by exact_mod_cast h.2)⟩

def point (q : ℚ) : Box := ⟨q,q⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def recip (a : Box) : Box := ⟨a.hi⁻¹,a.lo⁻¹⟩
def nonzero (a : Box) : Prop := 0 < a.lo ∨ a.hi < 0
instance (a : Box) : Decidable (nonzero a) :=
  inferInstanceAs (Decidable (0 < a.lo ∨ a.hi < 0))
def positivePart (a : Box) : Box := ⟨max 0 a.lo,max 0 a.hi⟩
def minimum (a b : Box) : Box := ⟨min a.lo b.lo,min a.hi b.hi⟩
def maximum (a b : Box) : Box := ⟨max a.lo b.lo,max a.hi b.hi⟩
def square (a : Box) : Box :=
  ⟨max 0 (mul a a).lo,(mul a a).hi⟩
def power (a : Box) (n : ℕ) : Box := ⟨a.lo^n,a.hi^n⟩

theorem point_sound (q : ℚ) : Contains (point q) (q : ℝ) := by
  exact ⟨le_rfl,le_rfl⟩

theorem add_sound {a b : Box} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (add a b) (x+y) := by
  unfold Contains add
  push_cast
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem neg_sound {a : Box} {x : ℝ}
    (hx : Contains a x) : Contains (neg a) (-x) := by
  unfold Contains neg
  push_cast
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

private theorem scale_range (t l u x : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    min (t*l) (t*u) ≤ t*x ∧ t*x ≤ max (t*l) (t*u) := by
  by_cases ht : 0 ≤ t
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ht),
      (mul_le_mul_of_nonneg_left hu ht).trans (le_max_right _ _)⟩
  · have ht' : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu ht'),
      (mul_le_mul_of_nonpos_left hl ht').trans (le_max_left _ _)⟩

/-- Four-corner multiplication is sound even when either interval crosses zero. -/
theorem mul_sound {a b : Box} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (mul a b) (x*y) := by
  have h := scale_range y (a.lo : ℝ) (a.hi : ℝ) x hx.1 hx.2
  have h' : min ((a.lo : ℝ)*y) ((a.hi : ℝ)*y) ≤ x*y ∧
      x*y ≤ max ((a.lo : ℝ)*y) ((a.hi : ℝ)*y) := by
    simpa only [mul_comm] using h
  have hl := scale_range (a.lo : ℝ) (b.lo : ℝ) (b.hi : ℝ) y hy.1 hy.2
  have hu := scale_range (a.hi : ℝ) (b.lo : ℝ) (b.hi : ℝ) y hy.1 hy.2
  unfold Contains mul
  push_cast
  exact ⟨(le_min ((min_le_left _ _).trans hl.1)
        ((min_le_right _ _).trans hu.1)).trans h'.1,
    h'.2.trans (max_le (hl.2.trans (le_max_left _ _))
        (hu.2.trans (le_max_right _ _)))⟩

private theorem inv_antitone_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y⁻¹ ≤ x⁻¹ := by
  have hy : 0 < y := hx.trans_le hxy
  rw [← one_div, ← one_div]
  apply (div_le_div_iff₀ hy hx).2
  simpa using hxy

private theorem inv_antitone_neg {x y : ℝ} (hy : y < 0) (hxy : x ≤ y) :
    y⁻¹ ≤ x⁻¹ := by
  have h := inv_antitone_pos (neg_pos.mpr hy) (neg_le_neg hxy)
  simpa only [inv_neg,neg_le_neg_iff] using h

/-- A proposed reciprocal is only usable when its input box excludes zero. -/
theorem recip_sound {a : Box} {x : ℝ}
    (ha : nonzero a) (hx : Contains a x) : Contains (recip a) x⁻¹ := by
  unfold Contains recip
  push_cast
  unfold nonzero at ha
  rcases ha with hl | hu
  · have hlR : 0 < (a.lo : ℝ) := by exact_mod_cast hl
    exact ⟨inv_antitone_pos (hlR.trans_le hx.1) hx.2,
      inv_antitone_pos hlR hx.1⟩
  · have huR : (a.hi : ℝ) < 0 := by exact_mod_cast hu
    exact ⟨inv_antitone_neg huR hx.2,
      inv_antitone_neg (hx.2.trans_lt huR) hx.1⟩

theorem positivePart_sound {a : Box} {x : ℝ} (hx : Contains a x) :
    Contains (positivePart a) (max 0 x) := by
  unfold Contains positivePart
  push_cast
  exact ⟨max_le_max le_rfl hx.1,max_le_max le_rfl hx.2⟩

theorem minimum_sound {a b : Box} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (minimum a b) (min x y) := by
  unfold Contains minimum
  push_cast
  exact ⟨min_le_min hx.1 hy.1,min_le_min hx.2 hy.2⟩

theorem maximum_sound {a b : Box} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) : Contains (maximum a b) (max x y) := by
  unfold Contains maximum
  push_cast
  exact ⟨max_le_max hx.1 hy.1,max_le_max hx.2 hy.2⟩

theorem square_sound {a : Box} {x : ℝ} (hx : Contains a x) :
    Contains (square a) (x^2) := by
  have h := mul_sound hx hx
  rw [← pow_two] at h
  unfold Contains square
  push_cast
  exact ⟨max_le (sq_nonneg _) h.1,h.2⟩

theorem power_sound {a : Box} {x : ℝ} (n : ℕ)
    (ha : 0 ≤ a.lo) (hx : Contains a x) : Contains (power a n) (x^n) := by
  have haR : 0 ≤ (a.lo : ℝ) := by exact_mod_cast ha
  unfold Contains power
  push_cast
  exact ⟨pow_le_pow_left₀ haR hx.1 n,pow_le_pow_left₀ (haR.trans hx.1) hx.2 n⟩

/-- Exact clipping by two independently justified bounds on the SAME real
quantity. This is not unconditional narrowing of a numerical interval. -/
def intersect (a b : Box) : Box := ⟨max a.lo b.lo,min a.hi b.hi⟩
theorem intersect_sound {a b : Box} {x : ℝ}
    (ha : Contains a x) (hb : Contains b x) : Contains (intersect a b) x := by
  unfold Contains intersect
  push_cast
  exact ⟨max_le ha.1 hb.1,le_min ha.2 hb.2⟩

/-- An expression is evaluated on a fixed assignment of real leaf values.
Leaves may be results of separately checked exp/log/sin/cos/atan/sqrt
evaluations; the arithmetic checker never confuses these with constants. -/
inductive Expr where
  | input (i : ℕ)
  | literal (q : ℚ)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)
  | sq (a : Expr)
  | pos (a : Expr)
  | min (a b : Expr)
  | max (a b : Expr)
  | pow (a : Expr) (n : ℕ)
  | round (a : Expr) (out : Box)

def Expr.sub (a b : Expr) : Expr := .add a (.neg b)
def Expr.div (a b : Expr) : Expr := .mul a (.inv b)

noncomputable def Expr.real (env : ℕ → ℝ) : Expr → ℝ
  | .input i => env i
  | .literal q => q
  | .add a b => a.real env + b.real env
  | .neg a => -a.real env
  | .mul a b => a.real env * b.real env
  | .inv a => (a.real env)⁻¹
  | .sq a => a.real env ^ 2
  | .pos a => Max.max 0 (a.real env)
  | .min a b => Min.min (a.real env) (b.real env)
  | .max a b => Max.max (a.real env) (b.real env)
  | .pow a n => a.real env ^ n
  | .round a _ => a.real env

def Expr.box (env : ℕ → Box) : Expr → Box
  | .input i => env i
  | .literal q => Swarm.BBFM7.RationalPhaseReplay.point q
  | .add a b => Swarm.BBFM7.RationalPhaseReplay.add (a.box env) (b.box env)
  | .neg a => Swarm.BBFM7.RationalPhaseReplay.neg (a.box env)
  | .mul a b => Swarm.BBFM7.RationalPhaseReplay.mul (a.box env) (b.box env)
  | .inv a => Swarm.BBFM7.RationalPhaseReplay.recip (a.box env)
  | .sq a => Swarm.BBFM7.RationalPhaseReplay.square (a.box env)
  | .pos a => Swarm.BBFM7.RationalPhaseReplay.positivePart (a.box env)
  | .min a b => Swarm.BBFM7.RationalPhaseReplay.minimum (a.box env) (b.box env)
  | .max a b => Swarm.BBFM7.RationalPhaseReplay.maximum (a.box env) (b.box env)
  | .pow a n => Swarm.BBFM7.RationalPhaseReplay.power (a.box env) n
  | .round _ out => out

def Expr.check (env : ℕ → Box) : Expr → Bool
  | .input _ | .literal _ => true
  | .add a b | .mul a b | .min a b | .max a b => a.check env && b.check env
  | .neg a | .sq a | .pos a => a.check env
  | .inv a => a.check env && decide (nonzero (a.box env))
  | .pow a _ => a.check env && decide (0 ≤ (a.box env).lo)
  | .round a out => a.check env && decide (encloses out (a.box env))

/-- Kernel soundness of a complete arithmetic expression, including
every outward rounding and every denominator check. -/
theorem Expr.sound (env : ℕ → Box) (v : ℕ → ℝ)
    (hv : ∀ i, Contains (env i) (v i)) (e : Expr)
    (h : e.check env = true) : Contains (e.box env) (e.real v) := by
  induction e with
  | input i => exact hv i
  | literal q => exact point_sound q
  | add a b ia ib =>
    simp only [Expr.check, Bool.and_eq_true] at h; obtain ⟨ha, hb⟩ := h
    exact add_sound (ia ha) (ib hb)
  | neg a ia => exact neg_sound (ia h)
  | mul a b ia ib =>
    simp only [Expr.check, Bool.and_eq_true] at h; obtain ⟨ha, hb⟩ := h
    exact mul_sound (ia ha) (ib hb)
  | inv a ia =>
    simp only [Expr.check, Bool.and_eq_true] at h; obtain ⟨ha, hb⟩ := h
    exact recip_sound (of_decide_eq_true hb) (ia ha)
  | sq a ia => exact square_sound (ia h)
  | pos a ia => exact positivePart_sound (ia h)
  | min a b ia ib =>
    simp only [Expr.check, Bool.and_eq_true] at h; obtain ⟨ha, hb⟩ := h
    exact minimum_sound (ia ha) (ib hb)
  | max a b ia ib =>
    simp only [Expr.check, Bool.and_eq_true] at h; obtain ⟨ha, hb⟩ := h
    exact maximum_sound (ia ha) (ib hb)
  | pow a n ia =>
    simp only [Expr.check, Bool.and_eq_true] at h; obtain ⟨ha, hb⟩ := h
    exact power_sound n (of_decide_eq_true hb) (ia ha)
  | round a out ia =>
    simp only [Expr.check, Bool.and_eq_true] at h; obtain ⟨ha, hb⟩ := h
    exact contains_of_encloses (of_decide_eq_true hb) (ia ha)

/-- Periodic reduction before any Taylor or midpoint enclosure. Unlike
repeated angle doubling, this incurs only 2|k| times the error in pi,
not a factor of 4 per doubling. -/
def piLo : ℚ := 314159265358979323846 / 100000000000000000000
def piErr : ℚ := 1 / 100000000000000000000

private theorem pi_error : |Real.pi - (piLo : ℝ)| ≤ (piErr : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  apply abs_le.mpr
  constructor <;> norm_num [piLo,piErr] at * <;> linarith

def reduced (q : ℚ) (k : ℤ) : ℚ := q - (k : ℚ)*(2*piLo)
def reductionError (k : ℤ) : ℚ := |(k : ℚ)| * (2 * piErr)

theorem periodic_box (q rad : ℚ) (k : ℤ) (x : ℝ)
    (hx : |x-(q : ℝ)| ≤ (rad : ℝ)) :
    |Real.cos x-Real.cos (reduced q k : ℝ)| ≤
        (rad : ℝ)+(reductionError k : ℝ) ∧
    |Real.sin x-Real.sin (reduced q k : ℝ)| ≤
        (rad : ℝ)+(reductionError k : ℝ) := by
  let y : ℝ := x-(k : ℝ)*(2*Real.pi)
  have he : y-(reduced q k : ℝ) =
      (x-(q : ℝ))-(k : ℝ)*(2*(Real.pi-(piLo : ℝ))) := by
    dsimp [y,reduced]
    push_cast
    ring
  have hr : |y-(reduced q k : ℝ)| ≤ (rad : ℝ)+(reductionError k : ℝ) := by
    rw [he]
    calc
      _ ≤ |x-(q : ℝ)|+|(k : ℝ)*(2*(Real.pi-(piLo : ℝ)))| := by
        simpa using abs_sub_le (x-(q : ℝ)) 0 ((k : ℝ)*(2*(Real.pi-(piLo : ℝ))))
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        unfold reductionError
        push_cast
        exact add_le_add hx (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left pi_error (by norm_num)) (abs_nonneg _))
  have hc : Real.cos y = Real.cos x := Real.cos_sub_int_mul_two_pi x k
  have hs : Real.sin y = Real.sin x := Real.sin_sub_int_mul_two_pi x k
  exact ⟨by simpa only [hc] using
      (Real.abs_cos_sub_cos_le y (reduced q k : ℝ)).trans hr,
    by simpa only [hs] using
      (Real.abs_sin_sub_sin_le y (reduced q k : ℝ)).trans hr⟩

/-- The original C++ small-angle branches need endpoint monotonicity,
rather than an unnecessarily wide midpoint enclosure. -/
theorem sin_small_interval (a b x : ℝ) (ha : 0 ≤ a) (hb : b ≤ 3/2)
    (hx : a ≤ x ∧ x ≤ b) :
    Real.sin a ≤ Real.sin x ∧ Real.sin x ≤ Real.sin b := by
  have hp := Real.pi_gt_three
  have ha' : a ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith [hx.1,hx.2]⟩
  have hx' : x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hb' : b ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [hx.1,hx.2],by linarith⟩
  exact ⟨Real.strictMonoOn_sin.monotoneOn ha' hx' hx.1,
    Real.strictMonoOn_sin.monotoneOn hx' hb' hx.2⟩

theorem cos_small_interval (a b x : ℝ) (ha : 0 ≤ a) (hb : b ≤ 3)
    (hx : a ≤ x ∧ x ≤ b) :
    Real.cos b ≤ Real.cos x ∧ Real.cos x ≤ Real.cos a := by
  have hp := Real.pi_gt_three
  have ha' : a ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ha,by linarith [hx.1,hx.2]⟩
  have hx' : x ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hb' : b ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hx.1,hx.2],by linarith⟩
  exact ⟨Real.strictAntiOn_cos.antitoneOn hx' hb' hx.2,
    Real.strictAntiOn_cos.antitoneOn ha' hx' hx.1⟩

-- Real interval expressions used by data() in the original phase code.
def modLowerExpr : Expr :=
  .sq (.div (.sub (.literal 1) (.input 0)) (.add (.literal 1) (.input 0)))

def phaseTestEnv : ℕ → Box := fun _ => ⟨1/2,3/4⟩

/-- Exact closed arithmetic replay, not a sampled real inequality. -/
theorem modLowerExpr_checked : modLowerExpr.check phaseTestEnv = true := by
  norm_num [modLowerExpr, Expr.sub, Expr.div, Expr.check, Expr.box, phaseTestEnv,
    nonzero, point, add, neg, mul, recip, square]

theorem modLowerExpr_box :
    modLowerExpr.box phaseTestEnv = ⟨1/49,1/9⟩ := by
  norm_num [modLowerExpr, Expr.sub, Expr.div, Expr.box, phaseTestEnv,
    point, add, neg, mul, recip, square]

theorem modLowerExpr_bound (z : ℝ) (hz : (1:ℝ)/2 ≤ z ∧ z ≤ 3/4) :
    (1:ℝ)/49 ≤ ((1-z)/(1+z))^2 ∧ ((1-z)/(1+z))^2 ≤ 1/9 := by
  have h := Expr.sound phaseTestEnv (fun _ => z)
    (fun _ => by simpa [Contains,phaseTestEnv] using hz)
    modLowerExpr modLowerExpr_checked
  rw [modLowerExpr_box] at h
  simpa [Contains,modLowerExpr,Expr.div,Expr.sub,Expr.real,div_eq_mul_inv,sub_eq_add_neg] using h

theorem reject_cross_zero :
    (Expr.inv (.input 0)).check (fun _ => ⟨-1,1⟩) = false := by decide

theorem reject_inward_round :
    (Expr.round (.literal 1) ⟨2,3⟩).check phaseTestEnv = false := by decide

theorem signed_product_box :
    (Expr.mul (.input 0) (.input 1)).box
      (fun i => if i=0 then ⟨-2,3⟩ else ⟨-4,5⟩) = ⟨-12,15⟩ := by
  norm_num [Expr.box, mul]

/-- Arithmetic expressions for the actual capped-geometric branch of
geom(r,K) in PR #160. The distributional identities are proved separately;
these expressions ensure the signed numerical evaluation cannot silently
change the formula. -/
def geomMeanExpr (k : ℕ) : Expr :=
  let r : Expr := .input 0
  .div (.mul r (.sub (.literal 1) (.pow r k))) (.sub (.literal 1) r)

def geomSecondExpr (k : ℕ) : Expr :=
  let r : Expr := .input 0
  .div (.mul r (.sub (.add (.literal 1) r)
    (.mul (.sub (.literal (2*(k : ℚ)+1))
      (.mul (.literal (2*(k : ℚ)-1)) r)) (.pow r k))))
    (.sq (.sub (.literal 1) r))

def geomVarExpr (k : ℕ) : Expr :=
  .pos (.sub (geomSecondExpr k) (.sq (geomMeanExpr k)))

theorem geomMeanExpr_real (v : ℕ → ℝ) (k : ℕ) :
    (geomMeanExpr k).real v = v 0 * (1-(v 0)^k)/(1-v 0) := by
  simp [geomMeanExpr,Expr.real,Expr.sub,Expr.div,sub_eq_add_neg,div_eq_mul_inv]

theorem geomSecondExpr_real (v : ℕ → ℝ) (k : ℕ) :
    (geomSecondExpr k).real v =
      v 0 * ((1+v 0)-((2*(k : ℝ)+1)-(2*(k : ℝ)-1)*v 0)*(v 0)^k) /
        (1-v 0)^2 := by
  simp [geomSecondExpr,Expr.real,Expr.sub,Expr.div,sub_eq_add_neg,div_eq_mul_inv]

theorem geomVarExpr_real (v : ℕ → ℝ) (k : ℕ) :
    (geomVarExpr k).real v =
      max 0 ((geomSecondExpr k).real v - ((geomMeanExpr k).real v)^2) := by
  simp [geomVarExpr,Expr.real,Expr.sub,sub_eq_add_neg]

def halfRatioEnv : ℕ → Box := fun _ => point (1/2)

theorem capped_geom_sample :
    (geomMeanExpr 2).check halfRatioEnv = true ∧
    (geomVarExpr 2).check halfRatioEnv = true ∧
    (geomMeanExpr 2).box halfRatioEnv = point (3/4) ∧
    (geomVarExpr 2).box halfRatioEnv = point (11/16) := by
  norm_num [geomMeanExpr, geomSecondExpr, geomVarExpr, Expr.sub, Expr.div,
    Expr.check, Expr.box, halfRatioEnv, nonzero, point, add, neg, mul, recip,
    square, positivePart, power]

/-- Largest angle x=64*8 used by the #160 19-level grid.
A small rational Taylor input can replace direct evaluation at x=512. -/
theorem large_angle_sample :
    |reduced 512 81| < 4 ∧ reductionError 81 < 1/100000000000000000 := by
  norm_num [reduced, reductionError, piLo, piErr]

end Swarm.BBFM7.RationalPhaseReplay
