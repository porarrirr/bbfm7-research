import Swarm.Contributions.BBFM7ModerateLedgerRounding
import Mathlib.Analysis.Real.Pi.Bounds

/-! Directed arithmetic for the unchanged moderate Gaussian ledger.
Every input is the original rational evaluator; no floating point,
external acceptance or independent path hypothesis is used. -/
namespace Swarm.BBFM7.SingleGeometricLedger
noncomputable section
set_option maxHeartbeats 4000000

private lemma exp_square_step (p : ℚ) : (p:ℝ)^2 ≤ (up (p*p):ℝ) := by
  have h := le_up (p*p : ℚ)
  have hr : (↑(p*p : ℚ):ℝ) ≤ (up (p*p):ℝ) := by exact_mod_cast h
  push_cast at hr
  simpa only [pow_two] using hr

private lemma exp_fold_bound (xs : List ℕ) (e : ℝ) (p : ℚ)
    (he : 0 ≤ e) (hp : e ≤ (p:ℝ)) :
    e^(2^xs.length : ℕ) ≤ (↑(xs.foldl (fun (q : ℚ) (_ : ℕ) => up (q*q)) p):ℝ) := by
  induction xs generalizing e p with
  | nil => simpa using hp
  | cons a xs ih =>
    have hsq : e^2 ≤ (up (p*p):ℝ) :=
      (pow_le_pow_left₀ he hp 2).trans (exp_square_step p)
    have h := ih (e^2) (up (p*p)) (sq_nonneg e) hsq
    simpa only [List.foldl_cons, List.length_cons, pow_succ (2:ℕ), ← pow_mul, Nat.mul_comm] using h

private theorem expUpperN_sound (x : ℚ) (n : ℕ) (hx : 0 ≤ x) :
    Real.exp (-(x:ℝ)) ≤
      (↑((List.range n).foldl (fun (p : ℚ) (_ : ℕ) => up (p*p)) (up (1/(1+x/2^n)))):ℝ) := by
  let y : ℝ := (x:ℝ)/2^n
  let a : ℚ := 1/(1+x/2^n)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hden : 0 < 1+y := by linarith
  have ha : (a:ℝ) = 1/(1+y) := by dsimp [a,y]; push_cast; rfl
  have hu : (a:ℝ) ≤ (up a:ℝ) := by exact_mod_cast (le_up a)
  have hstart : Real.exp (-y) ≤ (up a:ℝ) := by
    rw [Real.exp_neg, ← one_div]
    calc
      _ ≤ 1/(1+y) := one_div_le_one_div_of_le hden (by linarith only [Real.add_one_le_exp y])
      _ = (a:ℝ) := ha.symm
      _ ≤ _ := hu
  have h := exp_fold_bound (List.range n) (Real.exp (-y))
    (up a) (Real.exp_pos _).le hstart
  rw [List.length_range, ← Real.exp_nat_mul] at h
  have he : (↑(2^n:ℕ):ℝ)*(-y) = -(x:ℝ) := by
    dsimp [y]
    push_cast
    field_simp
  rw [he] at h
  exact h

/-- The literal 32-step rounded repeated-squaring evaluator bounds
the real exponential on the entire nonnegative rational domain. -/
theorem expUpper_sound (x : ℚ) (hx : 0 ≤ x) :
    Real.exp (-(x:ℝ)) ≤ (expUpper x : ℝ) :=
  expUpperN_sound x 32 hx

/-- The exact rational tail payment dominates the original unrounded
tangent-Gaussian expression. Combine with #566's mills_le_ledger
and normalized_slab; all rounding is directed. -/
theorem gaussianTail_arithmetic (d b : ℚ) (hd : 0 < d) (hb : 0 < b) :
    Real.exp (-(d:ℝ)*(b:ℝ)^2)*
      ((b:ℝ)*(b:ℝ)/(2*(d:ℝ)*(b:ℝ))+
       2*(b:ℝ)/(2*(d:ℝ)*(b:ℝ))^2+2/(2*(d:ℝ)*(b:ℝ))^3)
      ≤ (gaussianTail d b:ℝ) := by
  let x : ℚ := d*b*b
  let c : ℚ := 2*d*b
  let R : ℚ := b*b/c+2*b/c^2+2/c^3
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hR : 0 ≤ (R:ℝ) := by
    exact_mod_cast (show 0 ≤ R by dsimp [R,c]; positivity)
  have h := mul_le_mul_of_nonneg_right (expUpper_sound x hx) hR
  have hu : ((expUpper x*R:ℚ):ℝ) ≤ (up (expUpper x*R):ℝ) := by
    exact_mod_cast (le_up (expUpper x*R))
  have h' : Real.exp (-(x:ℝ))*(R:ℝ) ≤ (up (expUpper x*R):ℝ) :=
    h.trans (by push_cast at hu; exact hu)
  change _ ≤ (up (expUpper x*R):ℝ)
  convert h' using 1
  dsimp [x,R,c]
  push_cast
  ring

private theorem volume_bound (u s e : ℚ → ℚ) (c vu : ℚ) (M : ℕ) (hc : 0 ≤ c) (hv : 0 ≤ vu)
    (hu : ∀ x : ℚ, (x:ℝ) ≤ (u x:ℝ))
    (hs : ∀ x : ℚ, 0 ≤ x → Real.sqrt (x:ℝ) ≤ (s x:ℝ))
    (he : ∀ x : ℚ, 0 ≤ x → Real.exp (-(x:ℝ)) ≤ (e x:ℝ)) :
    Real.exp (-(c:ℝ)*(M:ℝ))*(Real.pi*Real.sqrt ((vu:ℝ)*(M:ℝ)))^3/3
      ≤ (u (e (c*M)*((22/7:ℚ)*s (vu*M))^3/3):ℝ) := by
  have hpi : Real.pi ≤ (22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have hroot := hs (vu*(M:ℚ)) (by positivity)
  push_cast at hroot
  have hprod : Real.pi*Real.sqrt ((vu:ℝ)*(M:ℝ)) ≤
      (22/7:ℝ)*(s (vu*(M:ℚ)):ℝ) :=
    mul_le_mul hpi hroot (Real.sqrt_nonneg _) (by norm_num)
  have hpow := pow_le_pow_left₀ (show 0 ≤ Real.pi*Real.sqrt ((vu:ℝ)*(M:ℝ)) by positivity) hprod 3
  have hexp := he (c*(M:ℚ)) (by positivity)
  push_cast at hexp
  have he0 : 0 ≤ (e (c*(M:ℚ)):ℝ) := (Real.exp_pos _).le.trans hexp
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul hexp hpow (by positivity) he0) (by norm_num : (0:ℝ) ≤ 3)
  have hu' := hu (e (c*M)*((22/7:ℚ)*s (vu*M))^3/3)
  push_cast at hu'
  simpa only [neg_mul] using hh.trans hu'

/-- Exact upper bound on the normalized high-frequency volume
payment at the lower row endpoint, valid for any natural M. -/
theorem volume_arithmetic (c vu : ℚ) (M : ℕ) (hc : 0 ≤ c) (hv : 0 ≤ vu) :
    Real.exp (-(c:ℝ)*(M:ℝ))*(Real.pi*Real.sqrt ((vu:ℝ)*(M:ℝ)))^3/3
      ≤ (volume c vu M:ℝ) :=
  volume_bound up su expUpper c vu M hc hv up_real
    (fun x hx => (sqrt_enclosure x hx).2.le) expUpper_sound

end
#print axioms expUpper_sound
#print axioms gaussianTail_arithmetic
#print axioms volume_arithmetic
end Swarm.BBFM7.SingleGeometricLedger
