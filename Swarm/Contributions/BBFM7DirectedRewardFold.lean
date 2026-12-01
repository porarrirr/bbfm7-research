import Swarm.Contributions.BBFM7DirectedCoverageCross

/-! The literal min-fold in #422's reward does not need a selected
witness or an assumption that its computed integral payment is sound.
Every active row is compared using its pointwise angular chord, and
the directed quadrature theorem handles the two integrals. -/

open Set MeasureTheory
open scoped Interval

namespace Swarm.BBFM7.DirectedRewardFold

open DirectedScalarReplay DirectedQuadratureSoundness DirectedCoverageCross

noncomputable section

def frac (x : Group) (N : ℚ) : ℚ :=
  if x.row.pl=0 then 1 else min 1 (up ((3/2)/(x.row.pl*(N/x.row.tu-1))))

def extra (x : Group) (N vu : ℚ) (power : ℕ) : ℚ :=
  down ((power:ℚ)*x.row.tl*max 0 (x.o-x.g)*(1-x.row.tu/N)/(2*vu))

theorem frac_bounds (x : Group) (N : ℚ) (hp : 0 ≤ x.row.pl)
    (hm : 0 < N/x.row.tu-1) : 0 ≤ frac x N ∧ frac x N ≤ 1 := by
  unfold frac
  split
  · norm_num
  · rename_i h
    have hpp : 0 < x.row.pl := lt_of_le_of_ne hp (Ne.symm h)
    have hh : 0 ≤ (3/2:ℚ)/(x.row.pl*(N/x.row.tu-1)) := by positivity
    exact ⟨le_min (by norm_num) (hh.trans (le_up _)),min_le_left _ _⟩

/-- Pointwise angular bounds alone suffice to justify the exact
checker loop. No choice of a minimizing physical row is required.
The lower bound on d is the proven rounded-grid consequence of
positive damp; an active extra is positive by the actual branch guard. -/
theorem reward_interval_sound_even
    (gs : List Group) (N a d vu : ℚ) (b : Option ℚ) (n power : ℕ)
    (l u : ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (hd : 1/(2*(grid:ℚ)) ≤ d) (ha : 0 ≤ a)
    (hal : (a:ℝ) ≤ l) (hlu : l ≤ u)
    (hub : ∀ v : ℚ, b=some v → u ≤ (v:ℝ))
    (hrows : ∀ x∈gs, 0 ≤ x.row.pl ∧ 0 < N/x.row.tu-1)
    (hbase : ∀ s ∈ Icc l u,
      F s ≤ s^(2*n)*Real.exp (-(d:ℝ)*s^2))
    (hchord : ∀ x∈gs, 0 < max 0 (x.o-x.g) →
      0 < extra x N vu power → frac x N < 1 →
      ∀ s ∈ Icc l u,
      F s ≤ (frac x N:ℝ)*(s^(2*n)*Real.exp (-(d:ℝ)*s^2))+
        (1-(frac x N:ℝ))*(s^(2*n)*Real.exp (-((d+extra x N vu power:ℚ):ℝ)*s^2))) :
    (∫ s in l..u,F s) ≤ (reward gs N a b d (2*n) vu power:ℝ) := by
  let J := moment d a b (2*n)
  let I := ∫ s in l..u,F s
  let G := fun D : ℚ => fun s : ℝ => s^(2*n)*Real.exp (-(D:ℝ)*s^2)
  have hGc (D : ℚ) : Continuous (G D) := by dsimp [G]; fun_prop
  have hJ := moment_interval_sound_even d a b n l u hd ha hal hlu hub
  have h0 : I ≤ (J:ℝ) :=
    (intervalIntegral.integral_mono_on hlu (hF.intervalIntegrable (μ := volume) l u)
      ((hGc d).intervalIntegrable (μ := volume) l u) hbase).trans hJ
  have hAlt (x : Group) (hx : x∈gs) (hgap : 0 < max 0 (x.o-x.g))
      (hc : 0 < extra x N vu power) (hf : frac x N < 1) :
      I ≤ (up (frac x N*J+(1-frac x N)*moment (d+extra x N vu power) a b (2*n)):ℝ) := by
    let c := extra x N vu power
    let f := frac x N
    have hdc : 1/(2*(grid:ℚ)) ≤ d+c := by
      dsimp [c]
      linarith only [hd,hc]
    have hK := moment_interval_sound_even (d+c) a b n l u hdc ha hal hlu hub
    have hf0 : (0:ℝ) ≤ f := by
      exact_mod_cast (frac_bounds x N (hrows x hx).1 (hrows x hx).2).1
    have hf1 : (f:ℝ) ≤ 1 := by exact_mod_cast hf.le
    have hC := intervalIntegral.integral_mono_on hlu (hF.intervalIntegrable (μ := volume) l u)
      ((((hGc d).const_mul (f:ℝ)).add ((hGc (d+c)).const_mul (1-(f:ℝ)))).intervalIntegrable (μ := volume) l u)
      (hchord x hx hgap hc hf)
    change I ≤ ∫ x in l..u,(f:ℝ)*G d x+(1-(f:ℝ))*G (d+c) x at hC
    rw [intervalIntegral.integral_add
      (((hGc d).const_mul (f:ℝ)).intervalIntegrable (μ := volume) l u)
      (((hGc (d+c)).const_mul (1-(f:ℝ))).intervalIntegrable (μ := volume) l u),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hC
    have h1 := mul_le_mul_of_nonneg_left hJ hf0
    have h2 := mul_le_mul_of_nonneg_left hK (sub_nonneg.mpr hf1)
    have h3 : I ≤ (f:ℝ)*(J:ℝ)+(1-(f:ℝ))*(moment (d+c) a b (2*n):ℝ) := by
      dsimp [I,G,J] at hC h1 h2 ⊢
      linarith only [hC,h1,h2]
    have hround := le_up (f*J+(1-f)*moment (d+c) a b (2*n))
    exact h3.trans (by exact_mod_cast hround)
  let step (ans : ℚ) (x : Group) : ℚ :=
    if max 0 (x.o-x.g)>0 ∧ extra x N vu power>0 ∧ frac x N<1 then
      min ans (up (frac x N*J+(1-frac x N)*moment (d+extra x N vu power) a b (2*n)))
    else ans
  have hstep (ans : ℚ) (x : Group) (hx : x∈gs) (hb : I ≤ (ans:ℝ)) :
      I ≤ (step ans x:ℝ) := by
    unfold step
    split
    · rename_i h
      push_cast
      exact le_min hb (hAlt x hx h.1 h.2.1 h.2.2)
    · exact hb
  have hfold : ∀ (xs : List Group) (ans : ℚ),
      (∀ x∈xs,x∈gs) → I ≤ (ans:ℝ) → I ≤ ((xs.foldl step ans : ℚ):ℝ) := by
    intro xs
    induction xs with
    | nil =>
      intro ans _ hb
      exact hb
    | cons x xs ih =>
      intro ans hsub hb
      change I ≤ ((xs.foldl step (step ans x) : ℚ):ℝ)
      apply ih
      · intro y hy
        exact hsub y (List.mem_cons_of_mem x hy)
      · exact hstep ans x (hsub x (by simp)) hb
  change I ≤ ((gs.foldl step J : ℚ):ℝ)
  exact hfold gs J (fun _ h => h) h0

end

#print axioms reward_interval_sound_even

end Swarm.BBFM7.DirectedRewardFold
