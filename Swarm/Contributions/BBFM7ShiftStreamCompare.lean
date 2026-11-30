import Swarm.Contributions.BBFM7ShiftStreamDepth

/-!
Soundness of the actual 128-bit Turan sign comparison in the external
finite bridge. The Lean arithmetic uses exact natural numbers, including
for shifts of size at least 128. No machine-overflow assumption is needed
for the logical checker.
-/

namespace Swarm.BBFM7.ShiftStream

def floorShift (a d : ℕ) : ℕ := a / 2^d

def ceilShift (a d : ℕ) : ℕ :=
  a / 2^d + if a % 2^d = 0 then 0 else 1

theorem floorShift_le (a d : ℕ) : floorShift a d * 2^d ≤ a := by
  have h := Nat.mod_add_div a (2^d)
  unfold floorShift
  rw [Nat.mul_comm]
  omega

theorem ceilShift_ge (a d : ℕ) : a ≤ ceilShift a d * 2^d := by
  have hm := Nat.mod_add_div a (2^d)
  have hr := Nat.mod_lt a (show 0 < (2:ℕ)^d by positivity)
  unfold ceilShift
  by_cases h : a % 2^d = 0
  · rw [ite_eq_left h, Nat.add_zero, Nat.mul_comm]
    omega
  · rw [ite_eq_right h, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / 2^d)]
    omega

theorem align_floor (a ea e : ℕ) (h : ea ≤ e) :
    floorShift a (e-ea) * 2^e ≤ a * 2^ea := by
  have hp : (2:ℕ)^e = 2^(e-ea) * 2^ea := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hp, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (floorShift_le a (e-ea))

theorem align_ceil (b eb e : ℕ) (h : eb ≤ e) :
    b * 2^eb ≤ ceilShift b (e-eb) * 2^e := by
  have hp : (2:ℕ)^e = 2^(e-eb) * 2^eb := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hp, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (ceilShift_ge b (e-eb))

/-- Integer comparator for rounded coefficients. The left product is
rounded down, the right product up, then the relative margin is paid
with one further upward shift. -/
def MarginCompare (a b ea eb : ℕ) : Prop :=
  let e := max ea eb
  let A := floorShift a (e-ea)
  let B := ceilShift b (e-eb)
  B + ceilShift B 38 ≤ A

instance (a b ea eb : ℕ) : Decidable (MarginCompare a b ea eb) := by
  unfold MarginCompare
  infer_instance

theorem marginCompare_sound (a b ea eb : ℕ)
    (h : MarginCompare a b ea eb) :
    (2^38+1) * (b * 2^eb) ≤ 2^38 * (a * 2^ea) := by
  let e := max ea eb
  let A := floorShift a (e-ea)
  let B := ceilShift b (e-eb)
  change B + ceilShift B 38 ≤ A at h
  have hceil := ceilShift_ge B 38
  have hsmall : (2^38+1) * B ≤ 2^38 * A := by
    norm_num at hceil ⊢
    omega
  have hA : A*2^e ≤ a*2^ea := align_floor a ea e (le_max_left _ _)
  have hB : b*2^eb ≤ B*2^e := align_ceil b eb e (le_max_right _ _)
  calc
    _ ≤ (2^38+1)*(B*2^e) := Nat.mul_le_mul_left _ hB
    _ = ((2^38+1)*B)*2^e := by ring
    _ ≤ (2^38*A)*2^e := Nat.mul_le_mul_right _ hsmall
    _ = 2^38*(A*2^e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hA

theorem mantissa_square (x : Mantissa) :
    x.value^2 = x.a^2 * 2^(2*x.e) := by
  unfold Mantissa.value
  rw [Nat.mul_comm 2 x.e, pow_mul]
  ring

theorem mantissa_product (x y : Mantissa) :
    x.value*y.value = x.a*y.a*2^(x.e+y.e) := by
  unfold Mantissa.value
  rw [pow_add]
  ring

theorem mantissa_compare_sound (l a r : Mantissa)
    (h : MarginCompare (a.a^2) (l.a*r.a) (2*a.e) (l.e+r.e)) :
    (1 + (2 : ℝ)^(-38 : ℤ)) * ((l.value : ℝ)*(r.value : ℝ)) ≤
      (a.value : ℝ)^2 := by
  have hn := marginCompare_sound _ _ _ _ h
  rw [← mantissa_square a, ← mantissa_product l r] at hn
  norm_num at hn
  have hc : (274877906945 : ℝ) * ((l.value : ℝ)*(r.value : ℝ)) ≤
      274877906944 * (a.value : ℝ)^2 := by
    exact_mod_cast hn
  norm_num
  linarith only [hc]

/-- A zero represented coefficient is a true zero, so the program's
early exit at a zero neighbor is sound. -/
theorem Expr.zero_mantissa_sound (t : Expr) (hd : t.depth ≤ 2^23)
    (h : t.eval.a = 0) : t.exactValue = 0 := by
  have ha := t.finite_accuracy hd
  have hz : t.eval.value = 0 := by simp [Mantissa.value, h]
  rw [hz, Nat.cast_zero] at ha
  have hp : 0 ≤ (t.exactValue : ℝ) := by positivity
  have hzero : (t.exactValue : ℝ) = 0 := by
    norm_num at ha
    linarith only [ha, hp]
  exact_mod_cast hzero

/-- The actual rounded comparison, with the depth bound proved for the
finite stream, implies the original exact integer coefficient inequality. -/
theorem Expr.rounded_triple_sound (l a r : Expr)
    (hl : l.depth ≤ 2^23) (hr : r.depth ≤ 2^23)
    (h : MarginCompare (a.eval.a^2) (l.eval.a*r.eval.a)
      (2*a.eval.e) (l.eval.e+r.eval.e)) :
    l.exactValue*r.exactValue ≤ a.exactValue^2 := by
  have hp := turan_from_directed_comparison
    (l.exactValue : ℝ) (a.exactValue : ℝ) (r.exactValue : ℝ)
    (l.eval.value : ℝ) (a.eval.value : ℝ) (r.eval.value : ℝ)
    (by positivity) (by positivity) (by positivity)
    (l.finite_accuracy hl) (r.finite_accuracy hr) a.eval_accuracy.1
    (mantissa_compare_sound l.eval a.eval r.eval h)
  exact_mod_cast hp

/-- The exact-row branch needs no relative margin, even at equality. -/
theorem Expr.exact_triple_sound (l a r : Expr)
    (hl : l.eval.e = 0) (ha : a.eval.e = 0) (hr : r.eval.e = 0)
    (h : l.eval.a*r.eval.a ≤ a.eval.a^2) :
    l.exactValue*r.exactValue ≤ a.exactValue^2 := by
  rw [← l.eval_zero_exp_exact hl, ← a.eval_zero_exp_exact ha,
    ← r.eval_zero_exp_exact hr]
  simpa [Mantissa.value, hl, ha, hr] using h

/-- Natural-number version of the executable branch structure of good()
in #160. The exact flag comes from checking every row exponent. -/
def goodTriple (l a r : Mantissa) (exactRow : Bool) : Bool :=
  if l.a = 0 ∨ r.a = 0 then true
  else if a.a = 0 then false
  else if exactRow then decide (l.a*r.a ≤ a.a^2)
  else decide (MarginCompare (a.a^2) (l.a*r.a) (2*a.e) (l.e+r.e))

theorem goodTriple_sound (l a r : Expr) (exactRow : Bool)
    (hl : l.depth ≤ 2^23) (hr : r.depth ≤ 2^23)
    (hex : exactRow = true → l.eval.e = 0 ∧ a.eval.e = 0 ∧ r.eval.e = 0)
    (h : goodTriple l.eval a.eval r.eval exactRow = true) :
    l.exactValue*r.exactValue ≤ a.exactValue^2 := by
  by_cases hz : l.eval.a = 0 ∨ r.eval.a = 0
  · rcases hz with hleft | hright
    · rw [l.zero_mantissa_sound hl hleft, Nat.zero_mul]
      exact Nat.zero_le _
    · rw [r.zero_mantissa_sound hr hright, Nat.mul_zero]
      exact Nat.zero_le _
  · by_cases hm : a.eval.a = 0
    · simp [goodTriple, hz, hm] at h
    · cases exactRow with
      | false =>
        have hc : MarginCompare (a.eval.a^2) (l.eval.a*r.eval.a)
            (2*a.eval.e) (l.eval.e+r.eval.e) := by
          simpa [goodTriple, hz, hm] using h
        exact l.rounded_triple_sound a r hl hr hc
      | true =>
        have hc : l.eval.a*r.eval.a ≤ a.eval.a^2 := by
          simpa [goodTriple, hz, hm] using h
        obtain ⟨hleft, hmid, hright⟩ := hex rfl
        exact l.exact_triple_sound a r hleft hmid hright hc

end Swarm.BBFM7.ShiftStream

#print axioms Swarm.BBFM7.ShiftStream.goodTriple_sound
