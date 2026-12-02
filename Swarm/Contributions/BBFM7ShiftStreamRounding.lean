import Mathlib.Tactic

/-! Natural-number model of the directed 64-bit mantissa addition in
the finite bridge. The representation is mathematical, without machine
overflow. The two branches reproduce the discarded bits of the actual
unsigned implementation. -/

namespace Swarm.BBFM7.ShiftStream

structure Mantissa where
  a : ℕ
  e : ℕ

def Mantissa.value (x : Mantissa) : ℕ := x.a * 2 ^ x.e

def Mantissa.Normal (x : Mantissa) : Prop :=
  x.a < 2 ^ 64 ∧ (0 < x.e → 2 ^ 63 ≤ x.a)

def orderedSum (x y : Mantissa) : ℕ :=
  x.a + y.a / 2 ^ (x.e - y.e)

def addOrdered (x y : Mantissa) : Mantissa :=
  if orderedSum x y < 2 ^ 64 then ⟨orderedSum x y, x.e⟩
  else ⟨orderedSum x y / 2, x.e + 1⟩

def addDown (x y : Mantissa) : Mantissa :=
  if y.e ≤ x.e then addOrdered x y else addOrdered y x

theorem ordered_normal (x y : Mantissa)
    (hx : x.Normal) (hy : y.Normal) :
    (addOrdered x y).Normal := by
  have hq : y.a / 2 ^ (x.e - y.e) ≤ y.a := Nat.div_le_self _ _
  have hs : orderedSum x y < 2 ^ 64 + 2 ^ 64 := by
    unfold orderedSum
    have ha := hx.1
    have hb := hy.1
    omega
  unfold addOrdered
  split
  · rename_i h
    refine ⟨h, ?_⟩
    intro he
    change 2 ^ 63 ≤ orderedSum x y
    unfold orderedSum
    have ha := hx.2 he
    exact Nat.le_trans ha (Nat.le_add_right _ _)
  · rename_i h
    refine ⟨?_, ?_⟩
    · change orderedSum x y / 2 < 2 ^ 64
      omega
    · intro _
      change 2 ^ 63 ≤ orderedSum x y / 2
      have hsge : 2 ^ 64 ≤ orderedSum x y := Nat.not_lt.mp h
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      have h64 : 2 ^ 63 * 2 = 2 ^ 64 := by norm_num
      rw [h64]
      exact hsge

/-- Aligning the smaller exponent discards a remainder strictly less
than one unit of the larger exponent. -/
theorem aligned_value (x y : Mantissa) (he : y.e ≤ x.e) :
    x.value + y.value =
      orderedSum x y * 2 ^ x.e +
        (y.a % 2 ^ (x.e - y.e)) * 2 ^ y.e := by
  have hp : (2 : ℕ) ^ x.e = 2 ^ (x.e - y.e) * 2 ^ y.e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  have hm := Nat.mod_add_div y.a (2 ^ (x.e - y.e))
  unfold Mantissa.value orderedSum
  calc
    _ = x.a * 2 ^ x.e +
        ((y.a % 2 ^ (x.e - y.e)) +
          2 ^ (x.e - y.e) * (y.a / 2 ^ (x.e - y.e))) * 2 ^ y.e := by rw [hm]
    _ = _ := by rw [hp]; ring

theorem aligned_remainder (x y : Mantissa) (he : y.e ≤ x.e) :
    (y.a % 2 ^ (x.e - y.e)) * 2 ^ y.e < 2 ^ x.e := by
  have hp : (2 : ℕ) ^ x.e = 2 ^ (x.e - y.e) * 2 ^ y.e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  rw [hp]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)

/-- Mathematical directed addition: lower bound, and at most one
relative unit of size 2^(-63) lost. The statement uses exact natural
cross-products, not floating-point comparisons. -/
theorem addOrdered_sound (x y : Mantissa) (hx : x.Normal)
    (he : y.e ≤ x.e) :
    (addOrdered x y).value ≤ x.value + y.value ∧
    (2 ^ 63 - 1) * (x.value + y.value) ≤
      2 ^ 63 * (addOrdered x y).value := by
  let s := orderedSum x y
  let A : ℕ := 2 ^ x.e
  let R : ℕ := (y.a % 2 ^ (x.e - y.e)) * 2 ^ y.e
  have htotal : x.value + y.value = s * A + R := aligned_value x y he
  have hR : R < A := aligned_remainder x y he
  by_cases hs : s < 2 ^ 64
  · have ha : (addOrdered x y).value = s * A := by
      unfold addOrdered
      rw [ite_eq_left hs]
      rfl
    have hpay : (2 ^ 63 - 1) * R ≤ s * A := by
      by_cases hz : x.e = 0
      · have hA : A = 1 := by simp [A, hz]
        have hzero : R = 0 := by omega
        simp [hzero]
      · have hn := hx.2 (Nat.pos_of_ne_zero hz)
        have hsn : 2 ^ 63 ≤ s := by
          dsimp [s, orderedSum]
          exact Nat.le_trans hn (Nat.le_add_right _ _)
        calc
          _ ≤ (2 ^ 63 - 1) * A := Nat.mul_le_mul_left _ (Nat.le_of_lt hR)
          _ ≤ s * A := Nat.mul_le_mul_right _ (by omega)
    constructor
    · rw [ha, htotal]
      omega
    · rw [ha, htotal, Nat.mul_add]
      calc
        _ ≤ (2 ^ 63 - 1) * (s * A) + s * A := Nat.add_le_add_left hpay _
        _ = _ := by
          norm_num
          ring
  · let D := (s % 2) * A
    have ha : (addOrdered x y).value = (s / 2) * (2 * A) := by
      unfold addOrdered
      rw [ite_eq_right hs]
      change (s / 2) * 2 ^ (x.e + 1) = _
      rw [pow_succ]
      ring
    have hsum : (addOrdered x y).value + D = s * A := by
      rw [ha]
      dsimp [D]
      calc
        _ = (s % 2 + 2 * (s / 2)) * A := by ring
        _ = _ := by rw [Nat.mod_add_div]
    have hloss : D + R ≤ 2 * A := by
      have hD : D ≤ A := by
        dsimp [D]
        simpa using Nat.mul_le_mul_right A (show s % 2 ≤ 1 by omega)
      omega
    have hpay : 2 ^ 63 * (D + R) ≤ x.value + y.value := by
      rw [htotal]
      calc
        _ ≤ 2 ^ 63 * (2 * A) := Nat.mul_le_mul_left _ hloss
        _ = 2 ^ 64 * A := by
          norm_num
          ring
        _ ≤ s * A := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by omega
    have heq : (addOrdered x y).value + (D + R) = x.value + y.value := by omega
    constructor
    · omega
    · have hh := congrArg (fun v : ℕ => 2 ^ 63 * v) heq
      rw [Nat.mul_add] at hh
      have hk : 2 ^ 63 * (x.value + y.value) =
          (2 ^ 63 - 1) * (x.value + y.value) + (x.value + y.value) := by
        norm_num
        ring
      omega

theorem addDown_normal (x y : Mantissa) (hx : x.Normal) (hy : y.Normal) :
    (addDown x y).Normal := by
  unfold addDown
  split
  · exact ordered_normal x y hx hy
  · exact ordered_normal y x hy hx

theorem addDown_sound (x y : Mantissa) (hx : x.Normal) (hy : y.Normal) :
    (addDown x y).value ≤ x.value + y.value ∧
    (2 ^ 63 - 1) * (x.value + y.value) ≤
      2 ^ 63 * (addDown x y).value := by
  unfold addDown
  split
  · rename_i h
    exact addOrdered_sound x y hx h
  · rename_i h
    simpa only [Nat.add_comm y.value x.value] using
      addOrdered_sound y x hy (by omega)

/-- A sound final comparison for arbitrary nonnegative exact and
lower-approximate coefficients. The relative lower bounds use the
worst-case depth envelope chosen in the complete external bridge. -/
theorem turan_from_directed_comparison (a b c la lb lc : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlb : 0 ≤ lb)
    (hleft : (1 - (2 : ℝ)^(-40 : ℤ)) * a ≤ la)
    (hright : (1 - (2 : ℝ)^(-40 : ℤ)) * c ≤ lc)
    (hmiddle : lb ≤ b)
    (hcompare : (1 + (2 : ℝ)^(-38 : ℤ)) * (la * lc) ≤ lb^2) :
    a * c ≤ b^2 := by
  have hq : 0 ≤ 1 - (2 : ℝ)^(-40 : ℤ) := by norm_num
  have hla : 0 ≤ la := le_trans (mul_nonneg hq ha) hleft
  have hprod := mul_le_mul hleft hright (mul_nonneg hq hc) hla
  have hpos : 0 ≤ 1 + (2 : ℝ)^(-38 : ℤ) := by norm_num
  have hh := mul_le_mul_of_nonneg_left hprod hpos
  have hconst : 1 ≤ (1 + (2 : ℝ)^(-38 : ℤ)) *
      (1 - (2 : ℝ)^(-40 : ℤ))^2 := by norm_num
  have hpay := mul_le_mul_of_nonneg_right hconst (mul_nonneg ha hc)
  have hmiddle2 : lb^2 ≤ b^2 := by
    nlinarith [mul_nonneg hlb hlb, mul_nonneg (sub_nonneg.mpr hmiddle) (add_nonneg (hlb.trans hmiddle) hlb)]
  calc
    a * c ≤ (1 + (2 : ℝ)^(-38 : ℤ)) *
        ((1 - (2 : ℝ)^(-40 : ℤ))^2 * (a * c)) := by nlinarith only [hpay]
    _ ≤ (1 + (2 : ℝ)^(-38 : ℤ)) * (la * lc) := by nlinarith only [hh]
    _ ≤ lb^2 := hcompare
    _ ≤ b^2 := hmiddle2

end Swarm.BBFM7.ShiftStream

#print axioms Swarm.BBFM7.ShiftStream.addDown_sound
#print axioms Swarm.BBFM7.ShiftStream.turan_from_directed_comparison
