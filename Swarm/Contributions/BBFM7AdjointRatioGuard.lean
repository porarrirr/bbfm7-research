import Swarm.Contributions.BBFM7AdjointDeficitResidual
import Swarm.Contributions.BBFM7LiteralRowTransport

/-! Uniform selected-row ratio guard. The entire 128-cell mesh is
covered by a single integer lower bound for expBox on [0,16].
Only the one constant natural computation is reduced by the kernel. -/

namespace Swarm.BBFM7.AdjointCarryTransport

open DirectedScalarReplay DirectedExp DirectedFiniteDominator
open LiteralRowTransport

lemma squareLoop_lower_mono (Q n : ℕ) (x y : ℕ × ℕ) (h : x.1≤y.1) :
    (squareLoop Q n x).1≤(squareLoop Q n y).1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change (squareLoop Q n x).1*(squareLoop Q n x).1/Q≤
      (squareLoop Q n y).1*(squareLoop Q n y).1/Q
    exact Nat.div_le_div_right (Nat.mul_le_mul ih ih)

private lemma rat_num_den (x : ℚ) (hx : 0≤x) :
    (x:ℝ)=(x.num.toNat:ℝ)/x.den := by
  have hn : 0≤x.num := Rat.num_nonneg.mpr hx
  have he : (x.num.toNat:ℤ)=x.num := Int.toNat_of_nonneg hn
  have heR : (x.num.toNat:ℝ)=(x.num:ℝ) := by exact_mod_cast he
  rw [Rat.cast_def,heR]

theorem expBox_lower16 (x : ℚ) (hx : 0≤x) (hx' : x≤16) :
    (1/10^8:ℚ)≤(expBox x).1 := by
  let a := x.num.toNat
  let b := x.den
  let seed := grid*(2^32-16)/2^32
  have hb : 0<b := x.den_pos
  have haR : (a:ℝ)/(b:ℝ)≤16 := by
    change (x.num.toNat:ℝ)/(x.den:ℝ)≤16
    rw [← rat_num_den x hx]
    exact_mod_cast hx'
  have ha : a≤16*b := by
    exact_mod_cast (div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)).1 haR
  have hs1 : seed*2^32≤grid*(2^32-16) := Nat.div_mul_le_self _ _
  have hs2 : b*(2^32-16)≤b*2^32-a := by
    have hadd : a+b*(2^32-16)≤b*2^32 := by
      calc
        a+b*(2^32-16)≤16*b+b*(2^32-16) := Nat.add_le_add_right ha _
        _=b*2^32 := by ring
    rw [Nat.add_comm a] at hadd
    exact (Nat.le_sub_iff_add_le (ha.trans (by
      have h2 : (16:ℕ)≤2^32 := by norm_num
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right b h2))).2 hadd
  have hseed : (seed,0).1≤(expSeed grid a (b*2^32)).1 := by
    change seed≤grid*(b*2^32-a)/(b*2^32)
    apply (Nat.le_div_iff_mul_le (show 0<b*2^32 by positivity)).2
    calc
      seed*(b*2^32)=b*(seed*2^32) := by ac_rfl
      _≤b*(grid*(2^32-16)) := Nat.mul_le_mul_left _ hs1
      _=grid*(b*(2^32-16)) := by ac_rfl
      _≤grid*(b*2^32-a) := Nat.mul_le_mul_left _ hs2
  have hh := squareLoop_lower_mono grid 32 (seed,0) (expSeed grid a (b*2^32)) hseed
  have hclosed : 10^12≤(squareLoop grid 32 (grid*(2^32-16)/2^32,0)).1 := by
    decide +kernel
  have hraw : 10^12≤(expBounds grid a b 32).1 := hclosed.trans hh
  unfold expBox expBoxR
  rw [ite_eq_right (by
    intro hbad
    rcases hbad with hlow|hhigh
    · linarith
    · have hx32 : x≤(2:ℚ)^32 := hx'.trans (by norm_num)
      linarith)]
  change (1/10^8:ℚ)≤((expBounds grid a b 32).1:ℚ)/(grid:ℚ)
  apply (le_div_iff₀ (by norm_num [grid] : (0:ℚ)<grid)).2
  norm_num [grid]
  exact_mod_cast hraw

lemma down_ge_step (x : ℚ) : x-1/(10:ℚ)^20≤down x := by
  have h := up_le_step (-x)
  unfold up at h
  rw [neg_neg] at h
  linarith only [h]

/-- All selected rows of the actual evaluator have a valid ratio, with
no extra cell guard, no floating-point test and no assumed positivity. -/
theorem selected_row_ratio (a b : ℚ) (j : ℕ)
    (hb : 0≤b) (hb' : b≤1) (hj : j≤16) :
    0≤(row a b j).rho ∧ (row a b j).rho<1 := by
  let tu : ℚ := b*((2:ℚ)^j/4096)
  let y := (expBox tu).1
  let pl := down (y/(1+y))
  let vl := down (pl*(1-pl))
  have ht0 : 0≤tu := by dsimp [tu]; positivity
  have ht16 : tu≤16 := by
    dsimp [tu]
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hj
    have hh := mul_le_of_le_one_left (show 0≤(2:ℚ)^j/4096 by positivity) hb'
    norm_num at h
    linarith only [h,hh]
  have hy : (1/10^8:ℚ)≤y := expBox_lower16 tu ht0 ht16
  have hy0 : 0≤y := (by norm_num : (0:ℚ)≤1/10^8).trans hy
  have hy1 : y≤1 := by
    have h := (expBox_sound tu ht0).1.trans
      (Real.exp_le_one_iff.mpr (by exact_mod_cast neg_nonpos.mpr ht0))
    exact_mod_cast h
  have hf : y/2≤y/(1+y) := by
    apply div_le_div_of_nonneg_left hy0 (by positivity)
    linarith only [hy1]
  have hf' : y/(1+y)≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<1+y)).2
    linarith only [hy1]
  have hpl : (1/10^9:ℚ)≤pl := by
    have h := down_ge_step (y/(1+y))
    dsimp [pl]
    linarith only [h,hf,hy]
  have hpl0 : 0≤pl := (by norm_num : (0:ℚ)≤1/10^9).trans hpl
  have hpl' : pl≤1/2 := (down_le _).trans hf'
  have hp : (1/10^9:ℚ)*(1/2)≤pl*(1-pl) :=
    mul_le_mul hpl (by linarith only [hpl']) (by norm_num) hpl0
  have hv : (1/10^10:ℚ)≤vl := by
    have h := down_ge_step (pl*(1-pl))
    dsimp [vl]
    linarith only [h,hp]
  have hv' : vl≤1/4 := (down_le _).trans (by nlinarith only [sq_nonneg (pl-1/2)])
  change 0≤up (1-2*vl) ∧ up (1-2*vl)<1
  exact ⟨(show 0≤1-2*vl by linarith only [hv']).trans (le_up _),
    by linarith only [up_le_step (1-2*vl),hv]⟩

theorem selected_ratio_guard (a b : ℚ) (cut : ℕ) (hc : 1≤cut) (hc' : cut≤4)
    (hb : 0≤b) (hb' : b≤1) :
    ∀ r∈selected (table a b) cut,0≤r.rho ∧ r.rho<1 := by
  rw [selected_exact a b cut hc hc']
  intro r hr
  rcases List.mem_map.mp hr with ⟨j,hj,rfl⟩
  exact selected_row_ratio a b j hb hb' (by have := List.mem_range.mp hj; omega)

#print axioms expBox_lower16
#print axioms selected_ratio_guard

end Swarm.BBFM7.AdjointCarryTransport
