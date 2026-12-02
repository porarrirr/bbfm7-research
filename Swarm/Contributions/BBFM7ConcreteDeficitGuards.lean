import Swarm.Contributions.BBFM7LiteralCarryResidual
import Swarm.Contributions.BBFM7LiteralRowTransport

/-! Strictly positive denominators of the *unchanged* directed signed
deficit evaluator. A single closed natural-number check covers all
selected rows of all pivot cells. No numerical oracle and no per-cell
comparison-law assumption. -/

namespace Swarm.BBFM7.ConcreteDeficitGuards

open DirectedExp DirectedScalarReplay LiteralCarryResidual
open LiteralCarryAdjoint

noncomputable section

lemma squareLoop_lower_mono (Q n : ℕ) (p q : ℕ × ℕ) (hp : p.1≤q.1) :
    (squareLoop Q n p).1≤(squareLoop Q n q).1 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    change (squareLoop Q n p).1*(squareLoop Q n p).1/Q≤
      (squareLoop Q n q).1*(squareLoop Q n q).1/Q
    exact Nat.div_le_div_right (Nat.mul_le_mul ih ih)

/-- Uniform lower seed for every x=a/b in [0,16]. The proof is just
integer division; the scaling factor is exactly the #422 factor 2^32. -/
lemma seed_lower_sixteen (a b : ℕ) (hb : 0<b) (ha : a≤16*b) :
    grid-400000000000≤(expSeed grid a (b*2^32)).1 := by
  change grid-400000000000≤grid*(b*2^32-a)/(b*2^32)
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  norm_num [grid] at *
  omega

/-- 32 natural squarings of the universal lower seed. This is the only
closed numerical check needed for the geometric-ratio guard. -/
theorem seed_lower_replay :
    10^12≤(squareLoop grid 32 (grid-400000000000,0)).1 := by
  decide +kernel

lemma expBounds_lower_sixteen (a b : ℕ) (hb : 0<b) (ha : a≤16*b) :
    10^12≤(expBounds grid a b 32).1 := by
  exact seed_lower_replay.trans (squareLoop_lower_mono grid 32
    (grid-400000000000,0) (expSeed grid a (b*2^32))
    (seed_lower_sixteen a b hb ha))

private lemma num_den_real (x : ℚ) (hx : 0≤x) :
    (x:ℝ)=(x.num.toNat:ℝ)/x.den := by
  have hn : 0≤x.num := Rat.num_nonneg.mpr hx
  have he : (x.num.toNat:ℤ)=x.num := Int.toNat_of_nonneg hn
  have heR : (x.num.toNat:ℝ)=(x.num:ℝ) := by exact_mod_cast he
  rw [Rat.cast_def,heR]

theorem expBox_lower_sixteen (x : ℚ) (hx : 0≤x) (hx16 : x≤16) :
    (1/10^8:ℚ)≤(expBox x).1 := by
  have hR : (x:ℝ)≤16 := by exact_mod_cast hx16
  rw [num_den_real x hx] at hR
  have hd : 0<(x.den:ℝ) := by exact_mod_cast x.den_pos
  have haR := (div_le_iff₀ hd).1 hR
  have ha : x.num.toNat≤16*x.den := by exact_mod_cast haR
  have h := expBounds_lower_sixteen x.num.toNat x.den x.den_pos ha
  have hx32 : x≤(2:ℚ)^32 := hx16.trans (by norm_num)
  unfold expBox
  rw [ite_eq_right (by exact not_or_intro (not_lt.mpr hx) (not_lt.mpr hx32))]
  have hq : (10^12:ℚ)≤((expBounds grid x.num.toNat x.den 32).1:ℚ) :=
    by exact_mod_cast h
  apply (le_div_iff₀ (by norm_num [grid] : (0:ℚ)<grid)).2
  norm_num [grid] at hq ⊢
  exact hq

lemma expBox_lower_le_one (x : ℚ) (hx : 0≤x) :
    (expBox x).1≤1 := by
  have h := (expBox_sound x hx).1.trans
    (Real.exp_le_one_iff.mpr (by exact_mod_cast neg_nonpos.mpr hx))
  exact_mod_cast h

lemma down_ge_grid (x : ℚ) : x-1/(grid:ℚ)≤down x := by
  have h := up_le_grid (-x)
  change -down (- -x)≤-x+1/(grid:ℚ) at h
  rw [neg_neg] at h
  linarith only [h]

/-- The real reason the selected comparison ratios cannot equal 1:
the largest selected argument is 16, even in the unbounded band.
Directed rounding of both logistic factors leaves a uniform
variance of at least 10^-9. Unselected high rows may have rho=1. -/
theorem selected_row_ratio (a b : ℚ) (j : ℕ)
    (hb0 : 0≤b) (hb1 : b≤1) (hj : j≤16) :
    0≤(row a b j).rho ∧ (row a b j).rho<1 := by
  let w : ℚ := (2:ℚ)^j/4096
  let t := b*w
  let y := (expBox t).1
  let p := down (y/(1+y))
  let v := down (p*(1-p))
  have hw : 0≤w := by dsimp [w]; positivity
  have ht : 0≤t := mul_nonneg hb0 hw
  have hw16 : w≤16 := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hj
    dsimp [w]
    norm_num at hp
    linarith only [hp]
  have htw : t≤w := by simpa [t] using mul_le_mul_of_nonneg_right hb1 hw
  have ht16 : t≤16 := htw.trans hw16
  have hy : (1/10^8:ℚ)≤y := expBox_lower_sixteen t ht ht16
  have hy1 : y≤1 := expBox_lower_le_one t ht
  have hy0 : 0≤y := by linarith only [hy]
  have hqlo : y/2≤y/(1+y) := by
    apply (le_div_iff₀ (by positivity : 0<1+y)).2
    nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  have hqhi : y/(1+y)≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<1+y)).2
    linarith only [hy1]
  have hp0 : (1/400000000:ℚ)≤p := by
    have h := down_ge_grid (y/(1+y))
    dsimp [p]
    norm_num [grid] at h ⊢
    linarith only [h,hqlo,hy]
  have hp1 : p≤1/2 := (down_le _).trans hqhi
  have hpp : 0≤p := by linarith only [hp0]
  have hvlo : (1/10^9:ℚ)≤v := by
    have h := down_ge_grid (p*(1-p))
    have hq : p/2≤p*(1-p) := by
      nlinarith only [mul_nonneg hpp (show 0≤1/2-p by linarith only [hp1])]
    dsimp [v]
    norm_num [grid] at h ⊢
    linarith only [h,hq,hp0]
  have hvhi : v≤1/4 := (down_le _).trans (by nlinarith only [sq_nonneg (p-1/2)])
  change 0≤up (1-2*v) ∧ up (1-2*v)<1
  constructor
  · have h := le_up (1-2*v)
    linarith only [h,hvhi]
  · have h := up_le_grid (1-2*v)
    norm_num [grid] at h
    linarith only [h,hvlo]

theorem selected_table_ratio (a b : ℚ) (cut : ℕ)
    (hc1 : 1≤cut) (hc4 : cut≤4) (hb0 : 0≤b) (hb1 : b≤1) :
    ∀ r∈DirectedFiniteDominator.selected (table a b) cut,0≤r.rho ∧ r.rho<1 := by
  rw [selected_table a b cut hc1 hc4]
  intro r hr
  rcases List.mem_map.mp hr with ⟨j,hj,rfl⟩
  have hj' : j<cut+13 := by simpa using hj
  exact selected_row_ratio a b j hb0 hb1 (by omega)

/-- All three count-band lower endpoints are at least 128. Avoid
a separate closed square-root positivity check. -/
theorem sqrtDown_pos_of_ge128 (N : ℚ) (hN : 128≤N) :
    0<(sqrtDown N:ℝ) := by
  have hN0 : 0≤N := by linarith
  have h := (sqrtRound_sound N hN0).2
  have hNR : (128:ℝ)≤N := by exact_mod_cast hN
  have h1 : (1:ℝ)≤Real.sqrt (N:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤N by linarith)
  change Real.sqrt (N:ℝ)≤((sqrtDown N+1/(grid:ℚ):ℚ):ℝ) at h
  push_cast at h
  norm_num [grid] at h
  linarith only [h,h1]

#print axioms seed_lower_replay
#print axioms selected_table_ratio
#print axioms sqrtDown_pos_of_ge128

end
end Swarm.BBFM7.ConcreteDeficitGuards
