import Swarm.Contributions.BBFM7ShiftStreamRounding

/-!
Soundness of the scalar expression DAG actually used by the finite shift
stream (#160). Sharing a node does not change its value or maximum path
depth. This file uses the addition model from #168; there is no executable
metaprogramming or native proof shortcut.
-/

namespace Swarm.BBFM7.ShiftStream

def doubleExact (x : Mantissa) : Mantissa :=
  if 2 ^ 63 ≤ x.a then ⟨x.a, x.e + 1⟩ else ⟨2 * x.a, x.e⟩

theorem doubleExact_normal (x : Mantissa) (hx : x.Normal) :
    (doubleExact x).Normal := by
  unfold doubleExact
  split
  · rename_i h
    exact ⟨hx.1, fun _ => h⟩
  · rename_i h
    constructor
    · change 2 * x.a < 2 ^ 64
      omega
    · intro he
      change 2 ^ 63 ≤ 2 * x.a
      have hh := hx.2 he
      omega

theorem doubleExact_value (x : Mantissa) :
    (doubleExact x).value = 2 * x.value := by
  unfold doubleExact
  split
  · simp only [Mantissa.value, pow_succ]
    ring
  · simp only [Mantissa.value]
    ring

theorem doubleExact_zero_exp (x : Mantissa)
    (h : (doubleExact x).e = 0) : x.e = 0 := by
  unfold doubleExact at h
  split at h
  · change x.e + 1 = 0 at h
    omega
  · exact h

/-- If an output exponent is zero, both input exponents were zero and
the operation is exact. This proves the exact-row flag in #160 without
any unproved assertion about the actual coefficient size. -/
theorem addOrdered_zero_exp (x y : Mantissa) (he : y.e ≤ x.e)
    (h : (addOrdered x y).e = 0) :
    x.e = 0 ∧ y.e = 0 ∧ (addOrdered x y).value = x.value + y.value := by
  unfold addOrdered at h ⊢
  split at h
  · rename_i hs
    change x.e = 0 at h
    have hy : y.e = 0 := by omega
    refine ⟨h, hy, ?_⟩
    rw [ite_eq_left hs]
    simp [Mantissa.value, orderedSum, h, hy]
  · change x.e + 1 = 0 at h
    omega

theorem addDown_zero_exp (x y : Mantissa) (h : (addDown x y).e = 0) :
    x.e = 0 ∧ y.e = 0 ∧ (addDown x y).value = x.value + y.value := by
  by_cases he : y.e ≤ x.e
  · simpa only [addDown, ite_eq_left he] using
      addOrdered_zero_exp x y he (by simpa only [addDown, ite_eq_left he] using h)
  · have hh := addOrdered_zero_exp y x (by omega)
      (by simpa only [addDown, ite_eq_right he] using h)
    exact ⟨hh.2.1, hh.1, by simpa only [addDown, ite_eq_right he, Nat.add_comm] using hh.2.2⟩

noncomputable def roundEps : ℝ := 1 / (2 : ℝ)^63

private theorem roundEps_nonneg : 0 ≤ roundEps := by norm_num [roundEps]
private theorem roundEps_le_one : roundEps ≤ 1 := by norm_num [roundEps]

theorem addDown_real_sound (x y : Mantissa) (hx : x.Normal) (hy : y.Normal) :
    ((addDown x y).value : ℝ) ≤ (x.value : ℝ) + (y.value : ℝ) ∧
    (1 - roundEps) * ((x.value : ℝ) + (y.value : ℝ)) ≤
      ((addDown x y).value : ℝ) := by
  have h := addDown_sound x y hx hy
  constructor
  · exact_mod_cast h.1
  · have hn := h.2
    norm_num at hn
    have hc : (9223372036854775807 : ℝ) * ((x.value : ℝ) + (y.value : ℝ)) ≤
        9223372036854775808 * ((addDown x y).value : ℝ) := by
      exact_mod_cast hn
    norm_num [roundEps]
    linarith only [hc]

/-- Induction step for the linear (rather than exponential) error
budget. A single rounded addition increments the maximum input depth. -/
theorem accumulate_add (a b l r out : ℝ) (d e : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : l ≤ a ∧ (1 - (d : ℝ) * roundEps) * a ≤ l)
    (hr : r ≤ b ∧ (1 - (e : ℝ) * roundEps) * b ≤ r)
    (hround : out ≤ l + r ∧ (1 - roundEps) * (l + r) ≤ out) :
    out ≤ a + b ∧
    (1 - ((max d e + 1 : ℕ) : ℝ) * roundEps) * (a + b) ≤ out := by
  let D : ℝ := ((max d e : ℕ) : ℝ)
  have hd : (d : ℝ) ≤ ((max d e : ℕ) : ℝ) := by exact_mod_cast (le_max_left d e)
  have he : (e : ℝ) ≤ ((max d e : ℕ) : ℝ) := by exact_mod_cast (le_max_right d e)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hld : (1 - D * roundEps) * a ≤ l :=
    (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hd roundEps_nonneg) 1) ha).trans hl.2
  have hrd : (1 - D * roundEps) * b ≤ r :=
    (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right he roundEps_nonneg) 1) hb).trans hr.2
  have hsum : (1 - D * roundEps) * (a + b) ≤ l + r := by
    rw [mul_add]
    exact add_le_add hld hrd
  have hpay : (1 - (D + 1) * roundEps) * (a + b) ≤
      (1 - roundEps) * ((1 - D * roundEps) * (a + b)) := by
    have hp := mul_nonneg (mul_nonneg hD (sq_nonneg roundEps)) (add_nonneg ha hb)
    nlinarith only [hp]
  refine ⟨hround.1.trans (add_le_add hl.1 hr.1), ?_⟩
  have hcast : ((max d e + 1 : ℕ) : ℝ) = D + 1 := by
    simp [D]
  rw [hcast]
  exact hpay.trans ((mul_le_mul_of_nonneg_left hsum
    (sub_nonneg.mpr roundEps_le_one)).trans hround.2)

inductive Expr where
  | zero
  | one
  | plus (x y : Expr)
  | twice (x : Expr)

def Expr.exactValue : Expr → ℕ
  | .zero => 0
  | .one => 1
  | .plus x y => x.exactValue + y.exactValue
  | .twice x => 2 * x.exactValue

def Expr.eval : Expr → Mantissa
  | .zero => ⟨0, 0⟩
  | .one => ⟨1, 0⟩
  | .plus x y => addDown x.eval y.eval
  | .twice x => doubleExact x.eval

def Expr.depth : Expr → ℕ
  | .zero => 0
  | .one => 0
  | .plus x y => max x.depth y.depth + 1
  | .twice x => x.depth

theorem Expr.eval_normal (t : Expr) : t.eval.Normal := by
  induction t with
  | zero => norm_num [Expr.eval, Mantissa.Normal]
  | one => norm_num [Expr.eval, Mantissa.Normal]
  | plus x y ihx ihy => exact addDown_normal x.eval y.eval ihx ihy
  | twice x ih => exact doubleExact_normal x.eval ih

theorem Expr.eval_zero_exp_exact (t : Expr) (h : t.eval.e = 0) :
    t.eval.value = t.exactValue := by
  induction t with
  | zero => rfl
  | one => rfl
  | plus x y ihx ihy =>
    obtain ⟨hx, hy, hv⟩ := addDown_zero_exp x.eval y.eval h
    change (addDown x.eval y.eval).value = x.exactValue + y.exactValue
    rw [hv, ihx hx, ihy hy]
  | twice x ih =>
    have hx := doubleExact_zero_exp x.eval h
    change (doubleExact x.eval).value = 2 * x.exactValue
    rw [doubleExact_value, ih hx]

/-- Every coefficient computation built from the exact leaves, shifts,
doubling and directed additions satisfies the claimed linear depth
budget, even if the computation shares subexpressions. -/
theorem Expr.eval_accuracy (t : Expr) :
    (t.eval.value : ℝ) ≤ (t.exactValue : ℝ) ∧
    (1 - (t.depth : ℝ) * roundEps) * (t.exactValue : ℝ) ≤
      (t.eval.value : ℝ) := by
  induction t with
  | zero => norm_num [Expr.eval, Expr.depth, Expr.exactValue, Mantissa.value]
  | one => norm_num [Expr.eval, Expr.depth, Expr.exactValue, Mantissa.value]
  | plus x y ihx ihy =>
    simpa only [Expr.eval, Expr.depth, Expr.exactValue, Nat.cast_add, Nat.cast_one] using
      accumulate_add (x.exactValue : ℝ) (y.exactValue : ℝ)
        (x.eval.value : ℝ) (y.eval.value : ℝ) ((addDown x.eval y.eval).value : ℝ)
        x.depth y.depth (by positivity) (by positivity) ihx ihy
        (addDown_real_sound x.eval y.eval x.eval_normal y.eval_normal)
  | twice x ih =>
    constructor
    · change ((doubleExact x.eval).value : ℝ) ≤ ((2 * x.exactValue : ℕ) : ℝ)
      rw [doubleExact_value]
      push_cast
      linarith only [ih.1]
    · change (1 - (x.depth : ℝ) * roundEps) * ((2 * x.exactValue : ℕ) : ℝ) ≤
        ((doubleExact x.eval).value : ℝ)
      rw [doubleExact_value]
      push_cast
      nlinarith only [ih.2]

theorem Expr.finite_accuracy (t : Expr) (hd : t.depth ≤ 2^23) :
    (1 - (2 : ℝ)^(-40 : ℤ)) * (t.exactValue : ℝ) ≤ (t.eval.value : ℝ) := by
  have h : (t.depth : ℝ) ≤ (2 : ℝ)^23 := by exact_mod_cast hd
  have heps : (t.depth : ℝ) * roundEps ≤ (2 : ℝ)^(-40 : ℤ) := by
    rw [roundEps]
    calc
      (t.depth : ℝ) * (1 / (2 : ℝ)^63) ≤ (2 : ℝ)^23 * (1 / (2 : ℝ)^63) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = (2 : ℝ)^(-40 : ℤ) := by norm_num
  have hq : 1 - (2 : ℝ)^(-40 : ℤ) ≤ 1 - (t.depth : ℝ) * roundEps := by
    linarith only [heps]
  exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans t.eval_accuracy.2

/-- Centered signed-index operations in the actual shift stream.
The input may already include reflection and zero extension. -/
def ExprRow := ℤ → Expr

def centeredPair (f : ExprRow) (w : ℤ) : ExprRow :=
  fun d => .plus (f (d-w)) (f (d+w))

def centeredSquare (f : ExprRow) (w : ℤ) : ExprRow :=
  fun d => .plus (.plus (f (d-w)) (f (d+w))) (.twice (f d))

def centeredAdd (f g : ExprRow) : ExprRow := fun d => .plus (f d) (g d)

theorem centeredPair_depth (f : ExprRow) (w : ℤ) (B : ℕ)
    (hf : ∀ d, (f d).depth ≤ B) (d : ℤ) :
    (centeredPair f w d).depth ≤ B + 1 := by
  change max (f (d-w)).depth (f (d+w)).depth + 1 ≤ B + 1
  exact Nat.add_le_add_right (max_le_iff.mpr ⟨hf _, hf _⟩) 1

theorem centeredSquare_depth (f : ExprRow) (w : ℤ) (B : ℕ)
    (hf : ∀ d, (f d).depth ≤ B) (d : ℤ) :
    (centeredSquare f w d).depth ≤ B + 2 := by
  change max (max (f (d-w)).depth (f (d+w)).depth + 1) (f d).depth + 1 ≤ B + 2
  have h1 : max (f (d-w)).depth (f (d+w)).depth ≤ B :=
    max_le_iff.mpr ⟨hf _, hf _⟩
  have h2 : max (max (f (d-w)).depth (f (d+w)).depth + 1) (f d).depth ≤ B + 1 :=
    max_le_iff.mpr ⟨by omega, by have h := hf d; omega⟩
  omega

theorem centeredAdd_depth (f g : ExprRow) (B C : ℕ)
    (hf : ∀ d, (f d).depth ≤ B) (hg : ∀ d, (g d).depth ≤ C) (d : ℤ) :
    (centeredAdd f g d).depth ≤ max B C + 1 := by
  change max (f d).depth (g d).depth + 1 ≤ max B C + 1
  exact Nat.add_le_add_right (max_le_iff.mpr
    ⟨(hf d).trans (le_max_left B C), (hg d).trans (le_max_right B C)⟩) 1

/-- Depth of the parallel mask pass in the literal algorithm. There
are min(r,v+1) squares and (v+1-r) pairs at layer r. -/
def preDepth (depth : ℕ → ℕ) (v r : ℕ) : ℕ :=
  depth r + 2 * min r (v+1) + (v+1-r)

/-- The descending sweep through n successive layers, starting at r.
At the deepest layer the parallel-pass depth is unchanged. -/
def descendDepth (pre : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => pre r
  | n+1, r => max (pre r) (descendDepth pre n (r+1)) + 1

def stepDepth (depth : ℕ → ℕ) (v r : ℕ) : ℕ :=
  descendDepth (preDepth depth v) (v+1-r) r

theorem preDepth_bound (depth : ℕ → ℕ) (v B : ℕ)
    (h : ∀ r, depth r ≤ B) (r : ℕ) :
    preDepth depth v r ≤ B + 2*(v+1) := by
  unfold preDepth
  have hr := h r
  by_cases hv : r ≤ v+1
  · rw [min_eq_left hv]
    omega
  · rw [min_eq_right (by omega : v+1 ≤ r)]
    omega

theorem descendDepth_bound (pre : ℕ → ℕ) (B : ℕ)
    (h : ∀ r, pre r ≤ B) (n r : ℕ) :
    descendDepth pre n r ≤ B+n := by
  induction n generalizing r with
  | zero => simpa only [descendDepth, Nat.add_zero] using h r
  | succ n ih =>
    rw [descendDepth]
    have hm : max (pre r) (descendDepth pre n (r+1)) ≤ B+n :=
      max_le_iff.mpr ⟨by have hh := h r; omega, ih _⟩
    omega

theorem stepDepth_bound (depth : ℕ → ℕ) (v B : ℕ)
    (h : ∀ r, depth r ≤ B) (r : ℕ) :
    stepDepth depth v r ≤ B+3*(v+1) := by
  unfold stepDepth
  exact (descendDepth_bound (preDepth depth v) (B+2*(v+1))
    (preDepth_bound depth v B h) (v+1-r) r).trans (by omega)

/-- The input lists the valuations in reverse chronological order. -/
def streamDepth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v::vs, r => stepDepth (streamDepth vs) v r

theorem streamDepth_bound (vs : List ℕ)
    (h : ∀ v ∈ vs, v ≤ 12) (r : ℕ) :
    streamDepth vs r ≤ 39 * vs.length := by
  induction vs generalizing r with
  | nil => simp [streamDepth]
  | cons v vs ih =>
    have hv : v ≤ 12 := h v (by simp)
    have ht : ∀ w ∈ vs, w ≤ 12 := by
      intro w hw
      exact h w (List.mem_cons_of_mem v hw)
    have hs := stepDepth_bound (streamDepth vs) v (39*vs.length) (ih ht) r
    change stepDepth (streamDepth vs) v r ≤ 39*(vs.length+1)
    omega

theorem streamDepth_finite (vs : List ℕ) (h : ∀ v ∈ vs, v ≤ 12)
    (hl : vs.length ≤ 8191) (r : ℕ) :
    streamDepth vs r < 2^23 := by
  have hh := streamDepth_bound vs h r
  omega

/-- Every actual valuation in the finite bridge is at most 12. -/
theorem finite_valuation_bound (m v : ℕ) (hm : 0 < m) (hm' : m ≤ 8191)
    (hd : 2^v ∣ m) : v ≤ 12 := by
  have hp : 2^v ≤ m := Nat.le_of_dvd hm hd
  by_contra! h
  have hh : (2:ℕ)^13 ≤ 2^v := by
    have he : v = 13+(v-13) := by omega
    calc
      (2:ℕ)^13 = 2^13 * 1 := by simp
      _ ≤ 2^13 * 2^(v-13) := Nat.mul_le_mul_left _ (Nat.pow_pos (by norm_num))
      _ = 2^v := by rw [← pow_add, ← he]
  omega

end Swarm.BBFM7.ShiftStream

#print axioms Swarm.BBFM7.ShiftStream.Expr.eval_accuracy
#print axioms Swarm.BBFM7.ShiftStream.Expr.eval_zero_exp_exact
#print axioms Swarm.BBFM7.ShiftStream.streamDepth_finite
