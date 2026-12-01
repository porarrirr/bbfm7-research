import Swarm.Contributions.BBFM7RationalTranscendentals

namespace Swarm.BBFM7.RoundedReplay

open Swarm.BBFM7.RationalTranscendentals

/-- Fixed dyadic grid: all rounding is integer floor/ceiling, not floating point. -/
def down (x : ℚ) (p : ℕ) : ℚ :=
  (⌊x * (2 : ℚ)^p⌋ : ℚ) / (2 : ℚ)^p

def up (x : ℚ) (p : ℕ) : ℚ :=
  (⌈x * (2 : ℚ)^p⌉ : ℚ) / (2 : ℚ)^p

def quantum (p : ℕ) : ℚ := 1 / (2 : ℚ)^p

theorem down_le (x : ℚ) (p : ℕ) : down x p ≤ x := by
  unfold down
  exact (div_le_iff₀ (by positivity)).2 (Int.floor_le _)

theorem le_up (x : ℚ) (p : ℕ) : x ≤ up x p := by
  unfold up
  exact (le_div_iff₀ (by positivity)).2 (Int.le_ceil _)

theorem down_error (x : ℚ) (p : ℕ) : x - down x p < quantum p := by
  have hp : 0 < (2 : ℚ)^p := by positivity
  have h := Int.lt_floor_add_one (x * (2 : ℚ)^p)
  unfold down quantum
  apply (lt_div_iff₀ hp).2
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith

theorem up_error (x : ℚ) (p : ℕ) : up x p - x < quantum p := by
  have hp : 0 < (2 : ℚ)^p := by positivity
  have h := Int.ceil_lt_add_one (x * (2 : ℚ)^p)
  unfold up quantum
  apply (lt_div_iff₀ hp).2
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith

/-- Clip to [-1,1] after rounding, preventing growth of trigonometric centers. -/
def unitRound (x : ℚ) (p : ℕ) : ℚ := max (-1) (min 1 (down x p))

theorem unitRound_bound (x : ℚ) (p : ℕ) : |unitRound x p| ≤ 1 := by
  unfold unitRound
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_error (x a e : ℝ) (hx : |x| ≤ 1) (he : |x-a| ≤ e) :
    |x - max (-1) (min 1 a)| ≤ e := by
  have hx' := abs_le.mp hx
  have he' := abs_le.mp he
  have he0 := (abs_nonneg _).trans he
  apply abs_le.mpr
  by_cases ha : a ≤ 1
  · rw [min_eq_right ha]
    by_cases hb : -1 ≤ a
    · rw [max_eq_right hb]
      exact he'
    · rw [max_eq_left (le_of_not_ge hb)]
      constructor <;> linarith
  · rw [min_eq_left (le_of_not_ge ha), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    constructor <;> linarith

theorem unitRound_sound (x e : ℝ) (a : ℚ) (p : ℕ)
    (hx : |x| ≤ 1) (he : |x-(a : ℝ)| ≤ e) :
    |x - (unitRound a p : ℝ)| ≤ e + (quantum p : ℝ) := by
  have h1 : (down a p : ℝ) ≤ (a : ℝ) := by exact_mod_cast down_le a p
  have h2 : (a : ℝ) - (down a p : ℝ) ≤ (quantum p : ℝ) := by
    exact_mod_cast (down_error a p).le
  have h : |x-(down a p : ℝ)| ≤ e+(quantum p : ℝ) := calc
    |x-(down a p : ℝ)| = |(x-(a : ℝ))+((a : ℝ)-(down a p : ℝ))| := by
      congr 1
      ring
    _ ≤ |x-(a : ℝ)| + |(a : ℝ)-(down a p : ℝ)| := abs_add_le _ _
    _ ≤ e + (quantum p : ℝ) := by rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  unfold unitRound
  push_cast
  exact clip_error _ _ _ hx h

/-- Trigonometric state has a single error radius and bounded dyadic centers. -/
structure TrigState where
  c : ℚ
  s : ℚ
  err : ℚ

def TrigState.Valid (a : TrigState) (x : ℝ) : Prop :=
  |Real.cos x-(a.c : ℝ)| ≤ (a.err : ℝ) ∧
  |Real.sin x-(a.s : ℝ)| ≤ (a.err : ℝ) ∧ |a.c| ≤ 1

def trigSeed (q : ℚ) (n p : ℕ) : TrigState :=
  ⟨unitRound (trigPoly q n).1 p, unitRound (trigPoly q n).2 p,
    up (trigError q n + quantum p) p⟩

theorem trigSeed_sound (q : ℚ) (n p : ℕ) (hn : 0 < n) (hq : |q| ≤ 1) :
    (trigSeed q n p).Valid q := by
  have hn' : 1 ≤ n := hn
  have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn'
  have h : |q| / ((n : ℚ)+1) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  obtain ⟨hc, hs⟩ := trig_poly_sound q n h
  have he : (trigError q n : ℝ) + (quantum p : ℝ) ≤
      (up (trigError q n + quantum p) p : ℝ) := by
    exact_mod_cast le_up (trigError q n + quantum p) p
  exact ⟨(unitRound_sound _ _ _ _ (Real.abs_cos_le_one _) hc).trans he,
    (unitRound_sound _ _ _ _ (Real.abs_sin_le_one _) hs).trans he,
    unitRound_bound _ _⟩

/-- One rounded doubling. The error update is linear and independent of angle. -/
def trigStep (p : ℕ) (a : TrigState) : TrigState :=
  ⟨unitRound (2*a.c^2-1) p, unitRound (2*a.s*a.c) p,
    up (4*a.err + quantum p) p⟩

theorem trigStep_sound (p : ℕ) (a : TrigState) (x : ℝ) (h : a.Valid x) :
    (trigStep p a).Valid (2*x) := by
  obtain ⟨hc, hs, hcb⟩ := h
  have hcb' : |(a.c : ℝ)| ≤ 1 := by exact_mod_cast hcb
  obtain ⟨hc', hs'⟩ := trig_double_step x a.c a.s a.err hc hs hcb'
  have hc'' : |Real.cos (2*x) - ((2*a.c^2-1 : ℚ) : ℝ)| ≤ 4*(a.err : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hc'
  have hs'' : |Real.sin (2*x) - ((2*a.s*a.c : ℚ) : ℝ)| ≤ 4*(a.err : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_ofNat] using hs'
  have he : 4*(a.err : ℝ) + (quantum p : ℝ) ≤
      (up (4*a.err + quantum p) p : ℝ) := by
    exact_mod_cast le_up (4*a.err + quantum p) p
  exact ⟨(unitRound_sound _ _ _ _ (Real.abs_cos_le_one _) hc'').trans he,
    (unitRound_sound _ _ _ _ (Real.abs_sin_le_one _) hs'').trans he,
    unitRound_bound _ _⟩

def trigLift (p : ℕ) : ℕ → TrigState → TrigState
  | 0, a => a
  | k+1, a => trigLift p k (trigStep p a)

theorem trigLift_sound (p k : ℕ) (a : TrigState) (x : ℝ) (h : a.Valid x) :
    (trigLift p k a).Valid ((2 : ℝ)^k*x) := by
  induction k generalizing a x with
  | zero => simpa [trigLift] using h
  | succ k ih =>
      rw [trigLift, show (2 : ℝ)^(k+1)*x = 2^k*(2*x) by rw [pow_succ]; ring]
      exact ih _ _ (trigStep_sound p a x h)

theorem trigStep_error (p : ℕ) (a : TrigState) :
    (trigStep p a).err ≤ 4*a.err + 2*quantum p := by
  have h := up_error (4*a.err+quantum p) p
  change up (4*a.err+quantum p) p ≤ _
  linarith

/-- Closed error budget after arbitrarily many doublings. The loose geometric
    majorant avoids division by 3 and is sufficient for fixed-point replay. -/
theorem trigLift_error (p k : ℕ) (a : TrigState) :
    (trigLift p k a).err + quantum p ≤ (4 : ℚ)^k * (a.err+quantum p) := by
  induction k generalizing a with
  | zero => simp [trigLift]
  | succ k ih =>
      have hq : 0 ≤ quantum p := by unfold quantum; positivity
      have h : (trigStep p a).err + quantum p ≤ 4*(a.err+quantum p) := by
        linarith [trigStep_error p a]
      rw [trigLift, pow_succ, mul_assoc]
      exact (ih (trigStep p a)).trans
        (mul_le_mul_of_nonneg_left h (by positivity))

/-- Endpoints for the exponential. Lower endpoint is clipped to zero because
    the true value is strictly positive. -/
def expRound (a : ℚ × ℚ) (p : ℕ) : ℚ × ℚ :=
  (max 0 (down a.1 p), up a.2 p)

def ExpValid (a : ℚ × ℚ) (x : ℝ) : Prop :=
  0 ≤ a.1 ∧ (a.1 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ (a.2 : ℝ)

theorem expRound_sound (a : ℚ × ℚ) (p : ℕ) (x : ℝ)
    (hl : (a.1 : ℝ) ≤ Real.exp x) (hu : Real.exp x ≤ (a.2 : ℝ)) :
    ExpValid (expRound a p) x := by
  have hL : (down a.1 p : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast down_le a.1 p
  have hU : (a.2 : ℝ) ≤ (up a.2 p : ℝ) := by exact_mod_cast le_up a.2 p
  refine ⟨le_max_left _ _, ?_, hu.trans hU⟩
  change ((max 0 (down a.1 p) : ℚ) : ℝ) ≤ Real.exp x
  push_cast
  exact max_le (Real.exp_pos x).le (hL.trans hl)

def expStep (p : ℕ) (a : ℚ × ℚ) : ℚ × ℚ :=
  expRound (a.1^2, a.2^2) p

theorem expStep_sound (p : ℕ) (a : ℚ × ℚ) (x : ℝ) (h : ExpValid a x) :
    ExpValid (expStep p a) (2*x) := by
  obtain ⟨h0, hl, hu⟩ := h
  have h0' : 0 ≤ (a.1 : ℝ) := by exact_mod_cast h0
  have hL : ((a.1^2 : ℚ) : ℝ) ≤ Real.exp (2*x) := by
    push_cast
    rw [two_mul, Real.exp_add, ← pow_two]
    exact pow_le_pow_left₀ h0' hl 2
  have hU : Real.exp (2*x) ≤ ((a.2^2 : ℚ) : ℝ) := by
    push_cast
    rw [two_mul, Real.exp_add, ← pow_two]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hu 2
  exact expRound_sound _ p _ hL hU

def expLift (p : ℕ) : ℕ → (ℚ × ℚ) → (ℚ × ℚ)
  | 0, a => a
  | k+1, a => expLift p k (expStep p a)

theorem expLift_sound (p k : ℕ) (a : ℚ × ℚ) (x : ℝ) (h : ExpValid a x) :
    ExpValid (expLift p k a) ((2 : ℝ)^k*x) := by
  induction k generalizing a x with
  | zero => simpa [expLift] using h
  | succ k ih =>
      rw [expLift, show (2 : ℝ)^(k+1)*x = 2^k*(2*x) by rw [pow_succ]; ring]
      exact ih _ _ (expStep_sound p a x h)

def expRounded (q : ℚ) (k n p : ℕ) : ℚ × ℚ :=
  expLift p k (expRound (expBounds (q/(2 : ℚ)^k) n 1) p)

def trigRounded (q : ℚ) (k n p : ℕ) : TrigState :=
  trigLift p k (trigSeed (q/(2 : ℚ)^k) n p)

private theorem scale_eq (q : ℚ) (k : ℕ) :
    (2 : ℝ)^k * ((q/(2 : ℚ)^k : ℚ) : ℝ) = (q : ℝ) := by
  push_cast
  field_simp

theorem expRounded_sound (q : ℚ) (k n p : ℕ)
    (hq : |q/(2 : ℚ)^k| ≤ 1) (hn : 0 < n) :
    ExpValid (expRounded q k n p) q := by
  obtain ⟨hl, hu⟩ := exp_bounds_sound (q/(2 : ℚ)^k) n 1 hn (by decide) (by simpa using hq)
  have h := expLift_sound p k _ _ (expRound_sound _ p _ hl hu)
  simpa only [expRounded, scale_eq] using h

theorem trigRounded_sound (q : ℚ) (k n p : ℕ)
    (hq : |q/(2 : ℚ)^k| ≤ 1) (hn : 0 < n) :
    (trigRounded q k n p).Valid q := by
  have h := trigLift_sound p k _ _ (trigSeed_sound (q/(2 : ℚ)^k) n p hn hq)
  simpa only [trigRounded, scale_eq] using h

/-- An inverse-log bracket checker that does not construct huge exact powers. -/
def logRoundedCheck (x l u : ℚ) (k n p : ℕ) : Bool :=
  decide (0 < x ∧ 0 < n ∧ |l/(2 : ℚ)^k| ≤ 1 ∧ |u/(2 : ℚ)^k| ≤ 1 ∧
    (expRounded l k n p).2 ≤ x ∧ x ≤ (expRounded u k n p).1)

theorem logRoundedCheck_sound (x l u : ℚ) (k n p : ℕ)
    (h : logRoundedCheck x l u k n p = true) :
    (l : ℝ) ≤ Real.log x ∧ Real.log x ≤ (u : ℝ) := by
  unfold logRoundedCheck at h
  obtain ⟨hx, hn, hl, hu, hL, hU⟩ := of_decide_eq_true h
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hL' : ((expRounded l k n p).2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hL
  have hU' : (x : ℝ) ≤ ((expRounded u k n p).1 : ℝ) := by exact_mod_cast hU
  exact ⟨(Real.le_log_iff_exp_le hx').2 ((expRounded_sound l k n p hl hn).2.2.trans hL'),
    (Real.log_le_iff_le_exp hx').2 (hU'.trans (expRounded_sound u k n p hu hn).2.1)⟩

end Swarm.BBFM7.RoundedReplay
