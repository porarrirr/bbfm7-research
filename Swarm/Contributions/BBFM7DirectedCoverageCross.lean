import Swarm.Contributions.BBFM7DirectedQuadratureSoundness

/-! Continuous coverage of the literal closed cells, including the
unbounded N band, and exact clamped slab geometry. The scalar cross
payment has no existential Young parameter or nonzero moment premise:
the zero-A and zero-J cases are handled analytically. -/

open Set MeasureTheory
open scoped Interval

namespace Swarm.BBFM7.DirectedCoverageCross

open DirectedScalarReplay DirectedQuadratureSoundness
open IntegratedChordSource

noncomputable section

/-- The finite set of adjacent closed unit cells covers the entire
closed interval. No floating-point floor or oracle is used. -/
theorem closed_grid_cover (n : ℕ) :
    ∀ x : ℝ, 0 ≤ x → x ≤ ((n+1:ℕ):ℝ) →
      ∃ i ≤ n, (i:ℝ) ≤ x ∧ x ≤ ((i+1:ℕ):ℝ) := by
  induction n with
  | zero =>
    intro x hx hu
    exact ⟨0, le_rfl, by simpa using hx, by simpa using hu⟩
  | succ n ih =>
    intro x hx hu
    by_cases h : ((n+1:ℕ):ℝ) ≤ x
    · exact ⟨n+1, le_rfl, h, hu⟩
    · obtain ⟨i,hi,hl,hr⟩ := ih x hx (le_of_not_ge h)
      exact ⟨i, hi.trans (Nat.le_succ n), hl, hr⟩

theorem pivot_cell_cover (u : ℝ) (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1) :
    ∃ i < 128, (((128+(i:ℚ))/256:ℚ):ℝ) ≤ u ∧
      u ≤ (((129+(i:ℚ))/256:ℚ):ℝ) := by
  have hx : 0 ≤ 256*u-128 := by linarith only [hu0]
  have hxu : 256*u-128 ≤ ((127+1:ℕ):ℝ) := by
    norm_num
    linarith only [hu1]
  obtain ⟨i,hi,hl,hr⟩ := closed_grid_cover 127 (256*u-128) hx hxu
  refine ⟨i, by exact_mod_cast (Nat.lt_succ_of_le hi : i < 128), ?_, ?_⟩
  · push_cast
    linarith only [hl]
  · push_cast at hr ⊢
    linarith only [hr]

def InBand (N : ℝ) (b : ℕ) : Prop :=
  ((band b).1:ℝ) ≤ N ∧
    ∀ U : ℚ, (band b).2 = some U → N ≤ (U:ℝ)

theorem N_band_cover (N : ℝ) (hN : 128 ≤ N) :
    ∃ b < 4, InBand N b := by
  by_cases h0 : N ≤ 144
  · refine ⟨0, by decide, ?_⟩
    simp [InBand,band,hN,h0]
  by_cases h1 : N ≤ 208
  · refine ⟨1, by decide, ?_⟩
    have h : (144:ℝ) ≤ N := le_of_lt (lt_of_not_ge h0)
    simp [InBand,band,h,h1]
  by_cases h2 : N ≤ 400
  · refine ⟨2, by decide, ?_⟩
    have h : (208:ℝ) ≤ N := le_of_lt (lt_of_not_ge h1)
    simp [InBand,band,h,h2]
  · refine ⟨3, by decide, ?_⟩
    have h : (400:ℝ) ≤ N := le_of_lt (lt_of_not_ge h2)
    simp [InBand,band,h]

theorem cell_cover (u N : ℝ) (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1)
    (hN : 128 ≤ N) :
    ∃ b < 4, ∃ i < 128, InBand N b ∧
      (((128+(i:ℚ))/256:ℚ):ℝ) ≤ u ∧
      u ≤ (((129+(i:ℚ))/256:ℚ):ℝ) := by
  obtain ⟨b,hb,hbN⟩ := N_band_cover N hN
  obtain ⟨i,hi,hl,hr⟩ := pivot_cell_cover u hu0 hu1
  exact ⟨b,hb,i,hi,hbN,hl,hr⟩

/-- The exact breakpoints in the executable middle-frequency loop.
The last pair is (2,2); it represents the moving final slab, not a
duplicate fixed interval. -/
theorem middle_grid_literal :
    (9/32:ℚ)::((List.range 33).map (fun i => (i:ℚ)/16)).filter
      (fun s => s>(9/32:ℚ)) =
      (9/32:ℚ)::((List.range 28).map (fun i => ((i+5:ℕ):ℚ)/16)) := by
  norm_num [List.range_succ]

def clipEdge (L U x : ℝ) : ℝ := max L (min U x)

theorem clipEdge_bounds (L U x : ℝ) (h : L ≤ U) :
    L ≤ clipEdge L U x ∧ clipEdge L U x ≤ U := by
  unfold clipEdge
  exact ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clipEdge_mono (L U x y : ℝ) (h : x ≤ y) :
    clipEdge L U x ≤ clipEdge L U y := by
  unfold clipEdge
  exact max_le_max le_rfl (min_le_min le_rfl h)

/-- Every nonempty clamped slab lies inside its original fixed
envelope; an empty slab has zero integral regardless of containment.
This is why a moving start at B*lambda*sqrt(V) does not create a gap. -/
theorem clipEdge_contained (L U x y : ℝ) (h : L ≤ U)
    (hn : clipEdge L U x < clipEdge L U y) :
    x ≤ clipEdge L U x ∧ clipEdge L U y ≤ y := by
  constructor
  · by_contra! hx
    have hxU : U < x := by
      by_contra! hxu
      have he : min U x = x := min_eq_right hxu
      unfold clipEdge at hx
      rw [he] at hx
      exact (not_lt_of_ge (le_max_right L x)) hx
    have he : clipEdge L U x = U := by
      unfold clipEdge
      rw [min_eq_left hxU.le,max_eq_right h]
    rw [he] at hn
    exact (not_lt_of_ge (clipEdge_bounds L U y h).2) hn
  · by_contra! hy
    have hyL : y < L := by
      by_contra! hyl
      unfold clipEdge at hy
      exact (not_lt_of_ge (max_le hyl (min_le_right U y))) hy
    have he : clipEdge L U y = L := by
      unfold clipEdge
      rw [max_eq_left ((min_le_right U y).trans hyL.le)]
    rw [he] at hn
    exact (not_lt_of_ge (clipEdge_bounds L U x h).1) hn

theorem moment_nonneg_even (d a : ℚ) (b : Option ℚ) (n : ℕ)
    (hd : 1/(2*(grid:ℚ)) ≤ d) (ha : 0 ≤ a)
    (hab : ∀ v : ℚ, b=some v → a ≤ v) :
    0 ≤ (DirectedScalarReplay.moment d a b (2*n):ℝ) := by
  have h := moment_interval_sound_even d a b n (a:ℝ) (a:ℝ)
    hd ha le_rfl le_rfl (fun v hv => by exact_mod_cast hab v hv)
  simpa using h

theorem moment_clipped_sound (d a : ℚ) (b : ℚ) (n : ℕ)
    (L U : ℝ) (hd : 1/(2*(grid:ℚ)) ≤ d) (ha : 0 ≤ a) (hab : a ≤ b)
    (hLU : L ≤ U) :
    (∫ s in (clipEdge L U (a:ℝ))..(clipEdge L U (b:ℝ)),
      s^(2*n)*Real.exp (-(d:ℝ)*s^2)) ≤
      (DirectedScalarReplay.moment d a (some b) (2*n):ℝ) := by
  have hm := clipEdge_mono L U (a:ℝ) (b:ℝ) (by exact_mod_cast hab)
  by_cases he : clipEdge L U (a:ℝ) = clipEdge L U (b:ℝ)
  · rw [he,intervalIntegral.integral_same]
    apply moment_nonneg_even d a (some b) n hd ha
    intro v hv
    simpa using hab.trans_eq (Option.some.inj hv)
  · have hc := clipEdge_contained L U (a:ℝ) (b:ℝ) hLU
      (lt_of_le_of_ne hm he)
    apply moment_interval_sound_even d a (some b) n _ _ hd ha hc.1 hm
    intro v hv
    have heq := Option.some.inj hv
    simpa [← heq] using hc.2

/-- A zero quadratic Young coefficient forces a nonpositive result,
even if the other quadratic coefficient is positive. No division by
that zero coefficient is performed. -/
private theorem zero_young (C K : ℝ) (hK : 0 ≤ K)
    (h : ∀ T : ℝ, 0 < T → C ≤ (T/2)*K) : C ≤ 0 := by
  by_contra! hc
  let T := C/(K+1)
  have hT : 0 < T := by dsimp [T]; positivity
  have h1 := h T hT
  have hTK : T*K ≤ C := by
    dsimp [T]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < K+1 by positivity)).2
    nlinarith only [hc]
  linarith only [h1,hTK,hc]

/-- Eliminate the free Young parameter from the signed cross payment,
including the A=0 and J=0 boundary cases. This is an arithmetic
consequence of the verified same-law inequality for every T>0. -/
theorem eliminate_young (C An Ap J K R : ℝ)
    (hAp : 0 ≤ Ap) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hR : 0 < R)
    (hsq : J*K ≤ R^2)
    (hFirst : C ≤ An*J)
    (hYoung : ∀ T : ℝ, 0 < T → C ≤ (1/(2*T))*(Ap^2*J)+(T/2)*K) :
    C ≤ min (An*J) (Ap*R) := by
  apply le_min hFirst
  by_cases hA : Ap=0
  · have h := zero_young C K hK (fun T hT => by simpa [hA] using hYoung T hT)
    simpa [hA] using h
  by_cases hJz : J=0
  · have h := zero_young C K hK (fun T hT => by simpa [hJz] using hYoung T hT)
    exact h.trans (mul_nonneg hAp hR.le)
  obtain ⟨T,hT,hb⟩ := scalar_young_witness Ap J K R
    (lt_of_le_of_ne hAp (Ne.symm hA)) (lt_of_le_of_ne hJ (Ne.symm hJz)) hR hsq
  exact (hYoung T hT).trans hb

/-- The exact rounded min expression in the #422 low-arc fold.
Unlike an existential-T interface, this theorem also covers empty
cells and a vanishing adverse second moment. -/
theorem directed_cross_sound (An Ap J K : ℚ) (C : ℝ)
    (hAp : 0 ≤ Ap) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hFirst : C ≤ (An:ℝ)*(J:ℝ))
    (hYoung : ∀ T : ℝ, 0 < T →
      C ≤ (1/(2*T))*((Ap:ℝ)^2*(J:ℝ))+(T/2)*(K:ℝ)) :
    C ≤ (up (min (An*J) (Ap*sqrtUp (J*K))):ℝ) := by
  have hs0 : 0 ≤ sqrtDown (J*K) := by unfold sqrtDown; positivity
  have hs : (0:ℚ) < sqrtUp (J*K) := by
    unfold sqrtUp
    have h : (0:ℚ) < 1/(grid:ℚ) := by norm_num [grid]
    linarith only [hs0,h]
  have hR : (0:ℝ) < sqrtUp (J*K) := by exact_mod_cast hs
  have hr := (sqrtRound_sound (J*K) (mul_nonneg hJ hK)).2
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  rw [Real.sq_sqrt (by exact_mod_cast mul_nonneg hJ hK : (0:ℝ) ≤ (J*K:ℚ))] at hsq
  push_cast at hsq
  have hh := eliminate_young C (An:ℝ) (Ap:ℝ) (J:ℝ) (K:ℝ)
    (sqrtUp (J*K):ℝ) (by exact_mod_cast hAp) (by exact_mod_cast hJ)
    (by exact_mod_cast hK) hR hsq hFirst hYoung
  have hrnd : (min (An*J) (Ap*sqrtUp (J*K)):ℚ) ≤ up (min (An*J) (Ap*sqrtUp (J*K))) := le_up _
  exact hh.trans (by exact_mod_cast hrnd)

/-- The rational high-tail evaluator bounds the analytic expression
in #421 before any transport to the actual source. -/
theorem tailExp2_scalar_sound (d a : ℚ) (hd : 0 < d) (ha : 0 ≤ a) :
    Real.exp (-(d:ℝ)*(a:ℝ))*((a:ℝ)^2/(d:ℝ)+
      2*(a:ℝ)/(d:ℝ)^2+2/(d:ℝ)^3) ≤ (tailExp2 d a:ℝ) := by
  have he := (expBox_sound (d*a) (mul_nonneg hd.le ha)).2
  have he' : Real.exp (-(d:ℝ)*(a:ℝ)) ≤ ((expBox (d*a)).2:ℝ) := by
    simpa [Rat.cast_mul,neg_mul] using he
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have haR : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hm := mul_le_mul_of_nonneg_right he'
    (show 0 ≤ (a:ℝ)^2/(d:ℝ)+2*(a:ℝ)/(d:ℝ)^2+2/(d:ℝ)^3 by positivity)
  have hr := le_up ((expBox (d*a)).2*(a^2/d+2*a/d^2+2/d^3))
  unfold tailExp2
  exact hm.trans (by exact_mod_cast hr)

end

#print axioms cell_cover
#print axioms middle_grid_literal
#print axioms clipEdge_contained
#print axioms moment_clipped_sound
#print axioms directed_cross_sound
#print axioms tailExp2_scalar_sound

end Swarm.BBFM7.DirectedCoverageCross
