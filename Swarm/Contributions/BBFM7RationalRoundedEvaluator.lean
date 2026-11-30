import Swarm.Contributions.BBFM7RationalInverseCertificate

namespace Swarm.BBFM7.RationalTranscendental

/-- Fixed dyadic grid; no floating-point rounding operation is trusted. -/
def down (x : ℚ) (p : ℕ) : ℚ :=
  (⌊x * (2 : ℚ)^p⌋ : ℚ) / (2 : ℚ)^p

def up (x : ℚ) (p : ℕ) : ℚ :=
  (⌈x * (2 : ℚ)^p⌉ : ℚ) / (2 : ℚ)^p

theorem down_le (x : ℚ) (p : ℕ) : down x p ≤ x := by
  unfold down
  exact (div_le_iff₀ (by positivity)).2 (Int.floor_le _)

theorem le_up (x : ℚ) (p : ℕ) : x ≤ up x p := by
  unfold up
  exact (le_div_iff₀ (by positivity)).2 (Int.le_ceil _)

theorem down_error (x : ℚ) (p : ℕ) : x - down x p < 1 / (2 : ℚ)^p := by
  have hp : 0 < (2 : ℚ)^p := by positivity
  have h := Int.lt_floor_add_one (x * (2 : ℚ)^p)
  unfold down
  apply (lt_div_iff₀ hp).2
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith

theorem up_error (x : ℚ) (p : ℕ) : up x p - x < 1 / (2 : ℚ)^p := by
  have hp : 0 < (2 : ℚ)^p := by positivity
  have h := Int.ceil_lt_add_one (x * (2 : ℚ)^p)
  unfold up
  apply (lt_div_iff₀ hp).2
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith

def roundBall (a : Ball) (p : ℕ) : Ball :=
  let c := down a.center p
  ⟨c, up (a.radius + |a.center - c|) p⟩

theorem roundBall_sound {a : Ball} {x : ℝ} (p : ℕ) (h : a.Holds x) :
    (roundBall a p).Holds x :=
  recenter_sound h (le_up _ _)

theorem roundBall_radius (a : Ball) (p : ℕ) :
    (roundBall a p).radius < a.radius + 2 / (2 : ℚ)^p := by
  have h := down_error a.center p
  have hh := up_error (a.radius + |a.center - down a.center p|) p
  rw [abs_of_nonneg (sub_nonneg.mpr (down_le _ _))] at hh
  unfold roundBall
  dsimp
  rw [abs_of_nonneg (sub_nonneg.mpr (down_le _ _))]
  linarith

def liftExpRounded (p : ℕ) : ℕ → Ball → Ball
  | 0, a => a
  | s + 1, a => liftExpRounded p s (roundBall (a.mul a) p)

theorem liftExpRounded_sound (p s : ℕ) (a : Ball) (x : ℝ)
    (h : a.Holds (Real.exp x)) :
    (liftExpRounded p s a).Holds (Real.exp ((2 : ℝ)^s * x)) := by
  induction s generalizing a x with
  | zero => simpa [liftExpRounded] using h
  | succ s ih =>
      have hh : (a.mul a).Holds (Real.exp (2*x)) := by
        rw [two_mul, Real.exp_add]
        exact mul_sound h h
      rw [liftExpRounded, show (2 : ℝ)^(s+1)*x = 2^s*(2*x) by
        rw [pow_succ]
        ring]
      exact ih _ _ (roundBall_sound p hh)

def roundPair (a : Ball × Ball) (p : ℕ) : Ball × Ball :=
  (roundBall a.1 p, roundBall a.2 p)

def liftTrigRounded (p : ℕ) : ℕ → (Ball × Ball) → (Ball × Ball)
  | 0, a => a
  | s + 1, a => liftTrigRounded p s (roundPair (doubleTrig a) p)

theorem liftTrigRounded_sound (p s : ℕ) (a : Ball × Ball) (x : ℝ)
    (hc : a.1.Holds (Real.cos x)) (hs : a.2.Holds (Real.sin x)) :
    (liftTrigRounded p s a).1.Holds (Real.cos ((2 : ℝ)^s*x)) ∧
    (liftTrigRounded p s a).2.Holds (Real.sin ((2 : ℝ)^s*x)) := by
  induction s generalizing a x with
  | zero => simpa [liftTrigRounded] using And.intro hc hs
  | succ s ih =>
      have h := liftTrig_sound 1 a x hc hs
      have hc' : (doubleTrig a).1.Holds (Real.cos (2*x)) := by
        simpa [liftTrig] using h.1
      have hs' : (doubleTrig a).2.Holds (Real.sin (2*x)) := by
        simpa [liftTrig] using h.2
      rw [liftTrigRounded, show (2 : ℝ)^(s+1)*x = 2^s*(2*x) by
        rw [pow_succ]
        ring]
      exact ih _ _ (roundBall_sound p hc') (roundBall_sound p hs')

def expRounded (x : ℚ) (s n p : ℕ) : Ball :=
  liftExpRounded p s (roundBall (expSmall (x / (2 : ℚ)^s) n) p)

def trigRounded (x : ℚ) (s n p : ℕ) : Ball × Ball :=
  liftTrigRounded p s (roundPair (trigSmall (x / (2 : ℚ)^s) n) p)

private theorem scale_eq (x : ℚ) (s : ℕ) :
    (2 : ℝ)^s * ((x / (2 : ℚ)^s : ℚ) : ℝ) = (x : ℝ) := by
  push_cast
  field_simp

theorem expRounded_sound (x : ℚ) (s n p : ℕ)
    (hx : |x / (2 : ℚ)^s| ≤ 1) (hn : 0 < n) :
    (expRounded x s n p).Holds (Real.exp (x : ℝ)) := by
  have hx' : |((x / (2 : ℚ)^s : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := liftExpRounded_sound p s _ _
    (roundBall_sound p (expSmall_sound _ n hx' hn))
  simpa only [expRounded, scale_eq] using h

theorem trigRounded_sound (x : ℚ) (s n p : ℕ)
    (hx : |x / (2 : ℚ)^s| ≤ 1) (hn : 0 < n) :
    (trigRounded x s n p).1.Holds (Real.cos (x : ℝ)) ∧
    (trigRounded x s n p).2.Holds (Real.sin (x : ℝ)) := by
  have hx' : |((x / (2 : ℚ)^s : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := trigSmall_sound _ n hx' hn
  have ht := liftTrigRounded_sound p s _ _
    (roundBall_sound p h.1) (roundBall_sound p h.2)
  simpa only [trigRounded, scale_eq] using ht

def logRoundedCheck (x l u : ℚ) (s n p : ℕ) : Bool :=
  decide (0 < x ∧ 0 < n ∧ |l / (2 : ℚ)^s| ≤ 1 ∧
    |u / (2 : ℚ)^s| ≤ 1 ∧
    (expRounded l s n p).upper ≤ x ∧ x ≤ (expRounded u s n p).lower)

theorem logRoundedCheck_sound (x l u : ℚ) (s n p : ℕ)
    (h : logRoundedCheck x l u s n p = true) :
    (l : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (u : ℝ) := by
  unfold logRoundedCheck at h
  obtain ⟨hx, hn, hl, hu, hL, hU⟩ := of_decide_eq_true h
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hL' : ((expRounded l s n p).upper : ℝ) ≤ (x : ℝ) := by exact_mod_cast hL
  have hU' : (x : ℝ) ≤ ((expRounded u s n p).lower : ℝ) := by exact_mod_cast hU
  exact ⟨(Real.le_log_iff_exp_le hx').2 ((upper_sound
    (expRounded_sound l s n p hl hn)).trans hL'),
    (Real.log_le_iff_le_exp hx').2 (hU'.trans (lower_sound
      (expRounded_sound u s n p hu hn)))⟩

end Swarm.BBFM7.RationalTranscendental
