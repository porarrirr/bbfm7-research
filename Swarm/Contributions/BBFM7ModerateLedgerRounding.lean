import Swarm.Contributions.BBFM7SingleGeometricLedger

/-! Soundness of the exact directed square roots already used in the
four-band ledger, with no floating point or modified evaluator. -/
namespace Swarm.BBFM7.SingleGeometricLedger

noncomputable section

theorem down_real (x : ℚ) : (down x : ℝ) ≤ (x : ℝ) := by
  exact_mod_cast down_le x

theorem up_real (x : ℚ) : (x : ℝ) ≤ (up x : ℝ) := by
  exact_mod_cast le_up x

lemma down_nonneg_of_nonneg (x : ℚ) (hx : 0 ≤ x) : 0 ≤ down x := by
  unfold down
  have hf : 0 ≤ ⌊x*(grid:ℚ)⌋ := Int.floor_nonneg.2 (by positivity)
  positivity

/-- The integer division in sl is a floor, not an additional error
requiring another grid unit: s² <= N/D < (s+1)². -/
theorem sqrt_enclosure (x : ℚ) (hx : 0 ≤ x) :
    (sl x : ℝ) ≤ Real.sqrt (x : ℝ) ∧
    Real.sqrt (x : ℝ) < (su x : ℝ) := by
  let n := x.num.toNat*grid*grid/x.den
  let s := Nat.sqrt n
  have hn : 0 ≤ x.num := Rat.num_nonneg.2 hx
  have he : (x.num.toNat : ℝ) = (x.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  have hx' : (x : ℝ) = (x.num.toNat : ℝ)/(x.den : ℝ) := by
    rw [Rat.cast_def, he]
  have hd : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  have hg : 0 < (grid : ℝ) := by norm_num [grid]
  have hnl : s^2 ≤ n := Nat.sqrt_le' n
  have hnu : n < (s+1)^2 := by
    simpa only [s, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n
  have hl : s^2*x.den ≤ x.num.toNat*grid*grid :=
    (Nat.le_div_iff_mul_le x.den_pos).1 hnl
  have hu : x.num.toNat*grid*grid < (s+1)^2*x.den :=
    (Nat.div_lt_iff_lt_mul x.den_pos).1 hnu
  have hlR : (s:ℝ)^2*(x.den:ℝ) ≤ (x.num.toNat:ℝ)*(grid:ℝ)*(grid:ℝ) := by
    exact_mod_cast hl
  have huR : (x.num.toNat:ℝ)*(grid:ℝ)*(grid:ℝ) < ((s:ℝ)+1)^2*(x.den:ℝ) := by
    exact_mod_cast hu
  have hslo : (sl x : ℝ) = (s:ℝ)/(grid:ℝ) := by
    simp [sl,s,n]
  have hsup : (su x : ℝ) = ((s:ℝ)+1)/(grid:ℝ) := by
    unfold su
    push_cast
    rw [hslo]
    ring
  have hlsq : ((s:ℝ)/(grid:ℝ))^2 ≤ (x:ℝ) := by
    rw [hx', div_pow]
    apply (div_le_div_iff₀ (by positivity) hd).2
    simpa only [pow_two, mul_assoc] using hlR
  have husq : (x:ℝ) < (((s:ℝ)+1)/(grid:ℝ))^2 := by
    rw [hx', div_pow]
    apply (div_lt_div_iff₀ hd (by positivity)).2
    simpa only [pow_two, mul_assoc] using huR
  have hxr : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  constructor
  · rw [hslo]
    have h := Real.sqrt_le_sqrt hlsq
    rw [Real.sqrt_sq (by positivity : 0 ≤ (s:ℝ)/(grid:ℝ))] at h
    exact h
  · rw [hsup]
    have h := Real.sqrt_lt_sqrt hxr husq
    rw [Real.sqrt_sq (by positivity : 0 ≤ ((s:ℝ)+1)/(grid:ℝ))] at h
    exact h

/-- Every positive integer row endpoint has a strictly positive
rounded lower square root, so the two divisions in momentAt are safe. -/
theorem sl_nat_pos (M : ℕ) (hM : 0 < M) : 0 < (sl (M:ℚ) : ℝ) := by
  have h := (sqrt_enclosure (M:ℚ) (by positivity)).2
  unfold su at h
  push_cast at h
  have hm : (1:ℝ) ≤ (M:ℝ) := by
    exact_mod_cast (show 1 ≤ M from hM)
  have hroot : (1:ℝ) ≤ Real.sqrt (M:ℝ) := by
    simpa using Real.sqrt_le_sqrt hm
  have hg : (1:ℝ)/(grid:ℝ) < 1 := by norm_num [grid]
  linarith only [h,hroot,hg]

end
#print axioms sqrt_enclosure
#print axioms sl_nat_pos
end Swarm.BBFM7.SingleGeometricLedger
