import Mathlib.Analysis.Real.Pi.Bounds
import Swarm.Contributions.BBFM7ModerateLedgerRounding

/-! The high-arc volume expression of the unchanged ledger, with
directed exponential and square-root enclosures. -/
namespace Swarm.BBFM7.ModerateHighArcRounding
open SingleGeometricLedger
noncomputable section

private def iter (p : ℚ) (n : ℕ) : ℚ :=
  (List.range n).foldl (fun q _ => up (q*q)) p

private theorem iter_sound (x : ℝ) (p : ℚ) (n : ℕ)
    (hp : Real.exp (-x)≤(p:ℝ)) :
    Real.exp (-((2:ℝ)^n*x))≤(iter p n:ℝ) := by
  induction n with
  | zero => simpa [iter] using hp
  | succ n ih =>
    have h0 : 0≤(iter p n:ℝ) := (Real.exp_pos _).le.trans ih
    have hs := pow_le_pow_left₀ (Real.exp_pos _).le ih 2
    rw [pow_two (Real.exp _),← Real.exp_add] at hs
    have hround := up_real (iter p n*iter p n)
    push_cast at hround
    have hstep : iter p (n+1)=up (iter p n*iter p n) := by
      unfold iter
      rw [List.range_succ,List.foldl_append]
      rfl
    rw [hstep,pow_succ]
    have he : -((2:ℝ)^n*2*x) = -((2:ℝ)^n*x)+ -((2:ℝ)^n*x) := by ring
    rw [he]
    exact hs.trans (by simpa only [pow_two] using hround)

theorem exp_upper_sound (x : ℚ) (hx : 0≤x) :
    Real.exp (-(x:ℝ))≤(expUpper x:ℝ) := by
  let y : ℚ := x/2^32
  have hy : 0≤(y:ℝ) := by exact_mod_cast (show 0≤y by dsimp [y]; positivity)
  have hlin := Real.add_one_le_exp (y:ℝ)
  have hpos : 0<1+(y:ℝ) := by linarith
  have h1 : Real.exp (-(y:ℝ))≤1/(1+(y:ℝ)) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ hpos (by linarith only [hlin])
  have hu := up_real (1/(1+y))
  push_cast at hu
  have h := iter_sound (y:ℝ) (up (1/(1+y))) 32 (h1.trans hu)
  have he : (2:ℝ)^32*(y:ℝ)=(x:ℝ) := by
    dsimp [y]
    push_cast
    ring
  rw [he] at h
  exact h

/-- The precise real endpoint volume is bounded by the original
rational volume evaluation; the two uses of this theorem are the
good-root and bad-root high-frequency charges. -/
theorem volume_sound (c vu : ℚ) (M : ℕ) (hc : 0≤c) (hvu : 0≤vu) :
    Real.exp (-(c:ℝ)*(M:ℝ))*(Real.pi*Real.sqrt ((vu:ℝ)*(M:ℝ)))^3/3 ≤
      (volume c vu M:ℝ) := by
  have hexp := exp_upper_sound (c*M) (by positivity)
  push_cast at hexp
  have hroot := (sqrt_enclosure (vu*M) (by positivity)).2.le
  push_cast at hroot
  have hroot0 : 0≤(su (vu*M):ℝ) := (Real.sqrt_nonneg _).trans hroot
  have hprod := mul_le_mul Real.pi_lt_d22_div_7.le hroot (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤22/7)
  have hpow := pow_le_pow_left₀ (show 0≤Real.pi*Real.sqrt ((vu:ℝ)*(M:ℝ)) by positivity) hprod 3
  have hmul := mul_le_mul hexp hpow (by positivity : 0≤(Real.pi*Real.sqrt ((vu:ℝ)*(M:ℝ)))^3)
    ((Real.exp_pos _).le.trans hexp)
  have hround := up_real (expUpper (c*M)*((22/7:ℚ)*su (vu*M))^3/3)
  push_cast at hround
  exact (div_le_div_of_nonneg_right hmul (by norm_num : (0:ℝ)≤3)).trans hround

end
#print axioms exp_upper_sound
#print axioms volume_sound
end Swarm.BBFM7.ModerateHighArcRounding
