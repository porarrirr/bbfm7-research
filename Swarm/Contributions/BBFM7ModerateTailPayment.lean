import Swarm.Contributions.BBFM7ModerateLedgerRounding
import Swarm.Contributions.BBFM7ModerateNormalizedSuffix

/-! Source semantics of the unchanged rational row and tailPayment.
Both moment columns are for the literal dependent joint law. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateTailPayment
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ModerateNormalizedSuffix SingleGeometricLedger
noncomputable section
set_option maxHeartbeats 4000000

private lemma prob_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    SmallTilt.prob x ≤ SmallTilt.prob y := by
  unfold SmallTilt.prob
  apply (div_le_div_iff₀ (show 0 < 1+x by positivity)
    (show 0 < 1+y by linarith)).2
  nlinarith only [hxy]

private lemma prob_sub_square {x : ℝ} (hx : 0 ≤ x) :
    SmallTilt.prob x-SmallTilt.prob (x^2) =
      x*(1-x)/((1+x)*(1+x^2)) := by
  unfold SmallTilt.prob
  field_simp [show 1+x ≠ 0 by positivity, show 1+x^2 ≠ 0 by positivity]
  ring

/-- Exact probability and weight bounds for every point in the closed
tilt interval. pu is the exact upper probability used by tailPayment. -/
theorem row_tail_bounds (lo hi : ℚ) (z : ℝ) (i : ℕ)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hz : 0 < z) (hz1 : z ≤ 1) :
    let r := row lo hi i
    0 ≤ (r.p:ℝ) ∧ (r.p:ℝ) ≤ SmallTilt.prob (levelTilt i z) ∧
      SmallTilt.prob (levelTilt i z) ≤ (r.pu:ℝ) ∧
      ModerateNormalizedSuffix.weight z i ≤ (r.B:ℝ) := by
  let r := row lo hi i
  let w : ℕ := 2^i
  let x : ℚ := lo^w
  let y : ℚ := hi^w
  let t := levelTilt i z
  let s : ℚ := y*(1-x)/((1+x)*(1+x*x))
  change 0 ≤ (r.p:ℝ) ∧ (r.p:ℝ) ≤ SmallTilt.prob t ∧
    SmallTilt.prob t ≤ (r.pu:ℝ) ∧ ModerateNormalizedSuffix.weight z i ≤ (r.B:ℝ)
  have hT := levelTilt_range i z hz hz1
  have hx0 : 0 ≤ (x:ℝ) := by
    change 0 ≤ ((lo^w:ℚ):ℝ)
    push_cast
    exact pow_nonneg hl _
  have ht0 : 0 ≤ t := hT.1.le
  have hx : (x:ℝ) ≤ t := by
    dsimp [t]
    rw [tilt_pow]
    push_cast [x,w]
    exact pow_le_pow_left₀ hl hzl _
  have hy : t ≤ (y:ℝ) := by
    dsimp [t]
    rw [tilt_pow]
    push_cast [y,w]
    exact pow_le_pow_left₀ hz.le hzh _
  have hxq : 0 ≤ x := by exact_mod_cast hx0
  have hp0 : 0 ≤ r.p := by
    change 0 ≤ down (x/(1+x))
    exact down_nonneg_of_nonneg _ (by positivity)
  have hpx : (r.p:ℝ) ≤ SmallTilt.prob (x:ℝ) := by
    change (down (x/(1+x)):ℝ) ≤ _
    have h := down_real (x/(1+x))
    unfold SmallTilt.prob
    push_cast at h
    exact h
  have hpu : SmallTilt.prob t ≤ (r.pu:ℝ) := by
    calc
      _ ≤ SmallTilt.prob (y:ℝ) := prob_mono hT.1.le hy
      _ = _ := by
        change SmallTilt.prob (y:ℝ) = ((y/(1+y):ℚ):ℝ)
        unfold SmallTilt.prob
        push_cast
        rfl
  have hP : SmallTilt.prob t ≤ (r.P:ℝ) := by
    calc
      _ ≤ (r.pu:ℝ) := hpu
      _ ≤ _ := by
        change ((y/(1+y):ℚ):ℝ) ≤ (up (y/(1+y)):ℝ)
        exact up_real _
  have hq : (r.q:ℝ) ≤ SmallTilt.prob (t^2) := by
    calc
      _ ≤ SmallTilt.prob ((x:ℝ)^2) := by
        change (down (x*x/(1+x*x)):ℝ) ≤ _
        have h := down_real (x*x/(1+x*x))
        unfold SmallTilt.prob
        push_cast at h
        simpa only [pow_two] using h
      _ ≤ _ := prob_mono (sq_nonneg _) (pow_le_pow_left₀ hx0 hx 2)
  have hb1 : SmallTilt.prob t-SmallTilt.prob (t^2) ≤ ((r.P-r.q:ℚ):ℝ) := by
    push_cast
    exact sub_le_sub hP hq
  have hnum : t*(1-t) ≤ (y:ℝ)*(1-(x:ℝ)) :=
    mul_le_mul hy (sub_le_sub_left hx 1) (sub_nonneg.mpr hT.2)
      (hT.1.le.trans hy)
  have hden : (1+(x:ℝ))*(1+(x:ℝ)^2) ≤ (1+t)*(1+t^2) :=
    mul_le_mul (by linarith only [hx])
      (by linarith only [pow_le_pow_left₀ hx0 hx 2])
      (by positivity) (add_nonneg zero_le_one ht0)
  have hnum0 : 0 ≤ (y:ℝ)*(1-(x:ℝ)) :=
    mul_nonneg (hT.1.le.trans hy) (sub_nonneg.mpr (hx.trans hT.2))
  have hs : (s:ℝ) = (y:ℝ)*(1-(x:ℝ))/((1+(x:ℝ))*(1+(x:ℝ)^2)) := by
    dsimp [s]
    push_cast
    rw [pow_two]
  have hb2 : SmallTilt.prob t-SmallTilt.prob (t^2) ≤ (s:ℝ) := by
    rw [prob_sub_square hT.1.le,hs]
    calc
      _ ≤ (y:ℝ)*(1-(x:ℝ))/((1+t)*(1+t^2)) :=
        div_le_div_of_nonneg_right hnum
          (mul_nonneg (add_nonneg zero_le_one ht0) (by positivity))
      _ ≤ _ := by
        apply (div_le_div_iff₀ (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one ht0) (by positivity))
          (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hx0) (by positivity))).2
        exact mul_le_mul_of_nonneg_left hden hnum0
  have hmin : SmallTilt.prob t-SmallTilt.prob (t^2) ≤
      min ((r.P:ℝ)-(r.q:ℝ)) (s:ℝ) := by
    exact le_min (by simpa only [Rat.cast_sub] using hb1) hb2
  have hB := up_real (2*(w:ℚ)*min (r.P-r.q) s)
  change ((2*(w:ℚ)*min (r.P-r.q) s:ℚ):ℝ) ≤ (r.B:ℝ) at hB
  push_cast [w] at hB
  refine ⟨by exact_mod_cast hp0,hpx.trans (prob_mono hx0 hx),hpu,?_⟩
  change 2*(2:ℝ)^i*(SmallTilt.prob t-SmallTilt.prob (t^2)) ≤ (r.B:ℝ)
  exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans hB

/-- The existing rational tailPayment dominates both actual normalized
moments; the hypotheses are just depth, row band and tilt interval. -/
theorem actual_row_tailPayment (d m M i : ℕ) (lo hi : ℚ) (z : ℝ)
    (U : Option ℕ) (hiD : i < d) (hM : 0 < M) (hm : M ≤ m)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hU : ∀ N : ℕ, U = some N → m ≤ N) :
    let r := row lo hi i
    let f := weightedLag (ModerateNormalizedSuffix.weight z i) i
    jointExpect d m m 0 z f/Real.sqrt (m:ℝ) ≤ ((tailPayment M U r).2:ℝ) ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2))/Real.sqrt (m:ℝ) ≤
      ((tailPayment M U r).1:ℝ) := by
  let r := row lo hi i
  let f := weightedLag (ModerateNormalizedSuffix.weight z i) i
  change jointExpect d m m 0 z f/Real.sqrt (m:ℝ) ≤ ((tailPayment M U r).2:ℝ) ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2))/Real.sqrt (m:ℝ) ≤
      ((tailPayment M U r).1:ℝ)
  let cQ : ℚ := if r.p=0 then 2*(r.w:ℚ) else min (2*(r.w:ℚ)) (r.B/r.p)
  let cR := cellC i (r.B:ℝ) (r.p:ℝ)
  let rootQ := su ((3/2:ℚ)*r.pu/(r.w:ℚ))
  let aQ := up (cQ*min ((3/2:ℚ)/sl (M:ℚ)) rootQ)
  let bQ := up (cQ*min (su (3/(M:ℚ))) rootQ)
  have hw : (r.w:ℝ) = (2:ℝ)^i := by
    change ((2^i:ℕ):ℝ) = _
    push_cast
    rfl
  obtain ⟨hp0,hpLo,hpHi,hB⟩ := row_tail_bounds lo hi z i hl hzl hzh hz hz1
  have hc : (cQ:ℝ) = cR := by
    by_cases h : r.p=0
    · have hr : (r.p:ℝ)=0 := by exact_mod_cast h
      unfold cQ cR cellC
      rw [ite_eq_left h,ite_eq_left hr]
      push_cast
      rw [hw]
    · have hr : (r.p:ℝ)≠0 := by exact_mod_cast h
      unfold cQ cR cellC
      rw [ite_eq_right h,ite_eq_right hr,Rat.cast_min]
      push_cast
      rw [hw]
  have hc0 : 0 ≤ cR := (cellC_bounds i z (r.B:ℝ) (r.p:ℝ) hz hz1 hp0 hpLo hB).1
  have hraw := normalized_cell_tail d m M i z (r.B:ℝ) (r.p:ℝ) (r.pu:ℝ)
    hiD hM hm hz hz1 hp0 hpLo hpHi hB
  have hpU0 : 0 ≤ r.pu := by
    exact_mod_cast (SmallTilt.prob_nonneg _ (levelTilt_range i z hz hz1).1.le).trans hpHi
  have hroot := (sqrt_enclosure ((3/2:ℚ)*r.pu/(r.w:ℚ)) (by positivity)).2.le
  push_cast at hroot
  rw [hw] at hroot
  have hsl := (sqrt_enclosure (M:ℚ) (by positivity)).1
  push_cast at hsl
  have hdiv : (3/2:ℝ)/Real.sqrt (M:ℝ) ≤ (((3/2:ℚ)/sl (M:ℚ)):ℝ) := by
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (sl_nat_pos M hM) hsl
  have hsq := (sqrt_enclosure (3/(M:ℚ)) (by positivity)).2.le
  push_cast at hsq
  have ha : jointExpect d m m 0 z f/Real.sqrt (m:ℝ) ≤ (aQ:ℝ) := by
    have hround := up_real (cQ*min ((3/2:ℚ)/sl (M:ℚ)) rootQ)
    rw [Rat.cast_mul,Rat.cast_min,Rat.cast_div,hc] at hround
    exact (hraw.1.trans (mul_le_mul_of_nonneg_left (min_le_min hdiv hroot) hc0)).trans hround
  have hb : Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2))/Real.sqrt (m:ℝ) ≤
      (bQ:ℝ) := by
    have hround := up_real (cQ*min (su (3/(M:ℚ))) rootQ)
    rw [Rat.cast_mul,Rat.cast_min,hc] at hround
    exact (hraw.2.trans (mul_le_mul_of_nonneg_left (min_le_min hsq hroot) hc0)).trans hround
  cases U with
  | none =>
    change _ ≤ (aQ:ℝ) ∧ _ ≤ (bQ:ℝ)
    exact ⟨ha,hb⟩
  | some N =>
    let capQ := up (r.B*su (N:ℚ)/(r.w:ℚ))
    have hN := hU N rfl
    have hm0 := hM.trans_le hm
    have hW := (weight_bounds i z hz hz1).1
    have hupper := normalized_layer_upper_row d m N i z (ModerateNormalizedSuffix.weight z i)
      (r.B:ℝ) hiD hm0 hN hz hW hB
    have hsN := (sqrt_enclosure (N:ℚ) (by positivity)).2.le
    push_cast at hsN
    have hround := up_real (r.B*su (N:ℚ)/(r.w:ℚ))
    push_cast at hround
    rw [hw] at hround
    have hcap : Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2))/
        Real.sqrt (m:ℝ) ≤ (capQ:ℝ) :=
      hupper.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsN (hW.trans hB)) (by positivity)).trans hround)
    have hfirst := OuterDependentMoments.joint_expect_le_sqrt_sq d m m 0 le_rfl z hz.le f
    have hcap1 := (div_le_div_of_nonneg_right hfirst (Real.sqrt_nonneg _)).trans hcap
    change _ ≤ ((min aQ capQ:ℚ):ℝ) ∧ _ ≤ ((min bQ capQ:ℚ):ℝ)
    rw [Rat.cast_min,Rat.cast_min]
    exact ⟨le_min ha hcap1,le_min hb hcap⟩

end
#print axioms row_tail_bounds
#print axioms actual_row_tailPayment
end Swarm.BBFM7.ModerateTailPayment
