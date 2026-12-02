import Swarm.Contributions.BBFM7PolarDyadicBudget

/-!
Put the actual floor capacities back into the normalized budgets.
The identities use the same variance, probability and dyadic level
definitions as the verified source path construction in #410.
-/
namespace Swarm.BBFM7.PolarDyadicBudget
open Finset
open SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open scoped BigOperators

noncomputable section

theorem floor_upper (m i : ℕ) :
    (levelRow i m:ℝ)*(W i:ℝ) ≤ (m:ℝ) := by
  rw [levelRow_div]
  unfold W
  exact_mod_cast Nat.div_mul_le_self m (2^i)

theorem floor_lower (m i : ℕ) (hm : 2048≤m) :
    (m:ℝ)*(1-(W i:ℝ)/2048) ≤ (levelRow i m:ℝ)*(W i:ℝ) := by
  have hw : 0<W i := by unfold W; positivity
  have hmod := Nat.mod_lt m hw
  have hdiv := Nat.mod_add_div m (W i)
  have hmod' : ((m%W i:ℕ):ℝ) < (W i:ℝ) := by exact_mod_cast hmod
  have hdiv' : ((m%W i:ℕ):ℝ)+(W i:ℝ)*((m/W i:ℕ):ℝ)=(m:ℝ) := by
    exact_mod_cast hdiv
  have hm' : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_right hm' (show 0 ≤ (W i:ℝ)/2048 by positivity)
  rw [levelRow_div]
  change _ ≤ ((m/W i:ℕ):ℝ)*(W i:ℝ)
  nlinarith only [hmod',hdiv',hmul]

def sourceCost (f : ℝ → ℕ → ℝ) (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*(W i:ℝ)*z*f z (W i)

theorem sourceCost_upper (f : ℝ → ℕ → ℝ) (d m : ℕ) (z : ℝ)
    (hz : 0 ≤ z) (hf : ∀ i, 0 ≤ f z (W i)) :
    sourceCost f d m z ≤ ((m:ℝ)*z)*(∑ i ∈ range d, f z (W i)) := by
  unfold sourceCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (floor_upper m i)
    (mul_nonneg hz (hf i))
  nlinarith only [h]

theorem actual_variance_eq (d m : ℕ) (z : ℝ) (hz : 0≤z) :
    refVariance d m z = sourceCost vRow d m z := by
  unfold refVariance sourceCost
  apply Finset.sum_congr rfl
  intro i _
  have hc : (2:ℝ)^i = (W i:ℝ) := by simp [W]
  have hw : 0<W i := by unfold W; positivity
  rw [hc,levelTilt_pow]
  change 2*(levelRow i m:ℝ)*(W i:ℝ)^2*variance (probability (z^W i)) = _
  rw [variance_ratio z hz _ hw]
  unfold vRow
  ring

theorem continuous_variance_lower (d m : ℕ) (l z u : ℝ)
    (hd : 6≤d) (hm : 2048≤m)
    (hl : 0≤l) (hlz : l≤z) (hzu : z≤u) :
    ((m:ℝ)*z)*
      (∑ i ∈ range 6, 2*(W i:ℝ)*lowRatio l u (W i)*(1-(W i:ℝ)/2048))
      ≤ refVariance d m z := by
  have hz : 0≤z := hl.trans hlz
  rw [actual_variance_eq d m z hz]
  have hsum : ((m:ℝ)*z)*
      (∑ i ∈ range 6, 2*(W i:ℝ)*lowRatio l u (W i)*(1-(W i:ℝ)/2048))
      ≤ sourceCost vRow 6 m z := by
    rw [Finset.mul_sum]
    unfold sourceCost
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < 6 := Finset.mem_range.mp hi
    have hW : (W i:ℝ) ≤ 2048 := by
      interval_cases i <;> norm_num [W]
    have hc : 0≤(1-(W i:ℝ)/2048) := by linarith
    have hf := floor_lower m i hm
    have hR := (ratio_cell l z u hl hlz hzu (W i)).1
    have hR0 : 0≤ratio z (W i) := by unfold ratio; positivity
    have ha := mul_le_mul_of_nonneg_left hR
      (show 0≤(m:ℝ)*(1-(W i:ℝ)/2048) by exact mul_nonneg (Nat.cast_nonneg _) hc)
    have hb := mul_le_mul_of_nonneg_right hf hR0
    have hh := mul_le_mul_of_nonneg_right (ha.trans hb)
      (show 0≤2*z*(W i:ℝ) by positivity)
    unfold vRow
    nlinarith only [hh]
  apply hsum.trans
  unfold sourceCost
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd)
  intro i _ _
  unfold vRow ratio
  positivity

/-- Independent copies of #462's actual deterministic costs, expressed
with the verified levelRow and levelTilt.  No failed #462 import. -/
def polarDen (p t : ℝ) : ℝ := 1-variance p*min 4 (t^2)
def polarCubic (p w : ℝ) : ℝ :=
  variance p*(1-2*p)*w^3/polarDen p (w*(1/4))
def polarQuartic (p w : ℝ) : ℝ :=
  variance p^2*w^4/(2*polarDen p (w*(1/4)))
def actualJ (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*
    max (2*polarCubic (probability (levelTilt i z)) ((2:ℝ)^i))
      (polarCubic (probability ((levelTilt i z)^2)) (2*(2:ℝ)^i))
def actualQ (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, 2*(levelRow i m:ℝ)*
    polarQuartic (probability (levelTilt i z)) ((2:ℝ)^i)

private lemma phase_id (z : ℝ) (hz : 0≤z) (w : ℕ) :
    1-2*probability (z^w)=phaseRatio z w := by
  unfold probability phaseRatio
  field_simp [show (1+z^w)≠0 by positivity]; ring

private lemma den_id (z : ℝ) (hz : 0≤z) (w : ℕ) (hw : 0<w) :
    polarDen (probability (z^w)) ((w:ℝ)*(1/4))=den z w := by
  unfold polarDen den
  rw [variance_ratio z hz w hw]
  congr 2
  ring

private lemma cubic_id (z : ℝ) (hz : 0≤z) (w : ℕ) (hw : 0<w) :
    polarCubic (probability (z^w)) (w:ℝ) =
      z*(w:ℝ)^3*(ratio z w*phaseRatio z w/den z w) := by
  unfold polarCubic
  rw [phase_id z hz w,den_id z hz w hw,variance_ratio z hz w hw]
  ring

private lemma quartic_id (z : ℝ) (hz : 0≤z) (w : ℕ) (hw : 0<w) :
    polarQuartic (probability (z^w)) (w:ℝ) =
      z*(w:ℝ)^4*(ratio z w*(z*ratio z w)/den z w)/2 := by
  unfold polarQuartic
  rw [den_id z hz w hw,variance_ratio z hz w hw]
  ring

theorem actual_cubic_eq (d m : ℕ) (z : ℝ) (hz : 0≤z) :
    actualJ d m z=sourceCost jRow d m z := by
  unfold actualJ sourceCost
  apply Finset.sum_congr rfl
  intro i _
  let w := W i
  have hc : (2:ℝ)^i = (w:ℝ) := by simp [w,W]
  have hw : 0<w := by unfold w W; positivity
  have hs : (z^w)^2=z^(2*w) := by rw [← pow_mul,mul_comm w 2]
  rw [hc,levelTilt_pow]
  change (levelRow i m:ℝ)*
    max (2*polarCubic (probability (z^w)) (w:ℝ))
      (polarCubic (probability ((z^w)^2)) (2*(w:ℝ))) = _
  rw [hs,cubic_id z hz w hw]
  have hc2 : (2:ℝ)*(w:ℝ)=((2*w:ℕ):ℝ) := by push_cast; rfl
  rw [hc2,cubic_id z hz (2*w) (by omega)]
  push_cast
  unfold jRow
  have hA : 2*(z*(w:ℝ)^3*(ratio z w*phaseRatio z w/den z w)) =
      (z*(w:ℝ)^3)*(2*ratio z w*phaseRatio z w/den z w) := by ring
  have hB : z*(2*(w:ℝ))^3*(ratio z (2*w)*phaseRatio z (2*w)/den z (2*w)) =
      (z*(w:ℝ)^3)*(8*ratio z (2*w)*phaseRatio z (2*w)/den z (2*w)) := by ring
  rw [hA,hB,← mul_max_of_nonneg _ _ (show 0≤z*(w:ℝ)^3 by positivity)]
  ring

theorem actual_quartic_eq (d m : ℕ) (z : ℝ) (hz : 0≤z) :
    actualQ d m z=sourceCost qRow d m z := by
  unfold actualQ sourceCost
  apply Finset.sum_congr rfl
  intro i _
  have hc : (2:ℝ)^i = (W i:ℝ) := by simp [W]
  rw [hc,levelTilt_pow]
  change 2*(levelRow i m:ℝ)*
    polarQuartic (probability (z^W i)) (W i:ℝ) = _
  rw [quartic_id z hz _ (by unfold W; positivity)]
  unfold qRow
  ring


/-- Directed interval denominator, on the very same continuous tilt cell. -/
def lowerDen (l u : ℝ) (w : ℕ) : ℝ :=
  1-u*highRatio l u w*min 4 (((w:ℝ)/4)^2)

theorem lowerDen_pos (l u : ℝ) (hl : 0≤l) (hlu : l≤u)
    (hu1 : u≤1/3) (w : ℕ) (hw : 0<w) :
    0 < lowerDen l u w := by
  have hu : 0≤u := hl.trans hlu
  have hr : highRatio l u w ≤ u^(w-1) := by
    unfold highRatio
    apply div_le_self (pow_nonneg hu _)
    nlinarith only [pow_nonneg hl w, sq_nonneg (l^w)]
  have hru : u*highRatio l u w ≤ u^w := by
    have h := mul_le_mul_of_nonneg_left hr hu
    rwa [← pow_succ', Nat.sub_add_cancel (show 1≤w by omega)] at h
  have hmin : 0≤min 4 (((w:ℝ)/4)^2) := le_min (by norm_num) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hru hmin
  unfold lowerDen
  by_cases h : w=1
  · subst w
    norm_num at hh ⊢
    linarith only [hh,hu1]
  · have hw2 : 2≤w := by omega
    have hp : u^w≤u^2 := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hw2
      rw [pow_add]
      have hn : u^n≤1 := by
        simpa using pow_le_pow_left₀ hu (show u≤1 by linarith) n
      simpa using mul_le_mul_of_nonneg_left hn (sq_nonneg u)
    have hsq : u^2≤(1/9:ℝ) := by
      nlinarith only [mul_nonneg (show 0≤1/3-u by linarith) (show 0≤1/3+u by linarith)]
    have hprod := mul_le_mul_of_nonneg_right (hp.trans hsq) hmin
    have hcap := mul_le_mul_of_nonneg_left
      (min_le_left (4:ℝ) (((w:ℝ)/4)^2)) (show 0≤(1/9:ℝ) by norm_num)
    linarith only [hh,hprod,hcap]

theorem lowerDen_le (l z u : ℝ) (hl : 0≤l) (hlz : l≤z)
    (hzu : z≤u) (w : ℕ) : lowerDen l u w ≤ den z w := by
  have hz := hl.trans hlz
  have h := mul_le_mul hzu (ratio_cell l z u hl hlz hzu w).2
    (show 0≤ratio z w by unfold ratio; positivity) (hz.trans hzu)
  have hh := mul_le_mul_of_nonneg_right h
    (show 0≤min 4 (((w:ℝ)/4)^2) from le_min (by norm_num) (sq_nonneg _))
  unfold lowerDen den
  linarith only [hh]

theorem phaseRatio_cell (l z : ℝ) (hl : 0≤l) (hlz : l≤z) (hz1 : z≤1)
    (w : ℕ) : 0≤phaseRatio z w ∧ phaseRatio z w≤phaseRatio l w := by
  have hz := hl.trans hlz
  have hp : z^w≤1 := by simpa using pow_le_pow_left₀ hz hz1 w
  have h := pow_le_pow_left₀ hl hlz w
  unfold phaseRatio
  constructor
  · exact div_nonneg (by linarith only [hp]) (by positivity)
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [h]

def upperCubic (l u : ℝ) (w : ℕ) : ℝ :=
  (w:ℝ)^2*max
    (2*highRatio l u w*phaseRatio l w/lowerDen l u w)
    (8*highRatio l u (2*w)*phaseRatio l (2*w)/lowerDen l u (2*w))

def upperQuartic (l u : ℝ) (w : ℕ) : ℝ :=
  (w:ℝ)^3*highRatio l u w*(u*highRatio l u w)/lowerDen l u w

private theorem fraction_upper (c a A b B d D : ℝ) (hc : 0≤c)
    (ha : 0≤a) (hb : 0≤b) (haa : a≤A) (hbb : b≤B)
    (hD : 0<D) (hd : D≤d) : c*a*b/d ≤ c*A*B/D := by
  have hA := ha.trans haa
  have hB := hb.trans hbb
  have hn := mul_le_mul (mul_le_mul_of_nonneg_left haa hc) hbb hb (mul_nonneg hc hA)
  calc
    _ ≤ c*A*B/d := div_le_div_of_nonneg_right hn (hD.le.trans hd)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hc hA) hB) hD hd

theorem angular_rows_cell (l z u : ℝ) (hl : 0≤l) (hlz : l≤z)
    (hzu : z≤u) (hu1 : u≤1/3) (w : ℕ) (hw : 0<w) :
    jRow z w≤upperCubic l u w ∧ qRow z w≤upperQuartic l u w := by
  have hz := hl.trans hlz
  have hlu := hlz.trans hzu
  have hz1 : z≤1 := by linarith only [hzu,hu1]
  have hr (v : ℕ) : 0≤ratio z v := by unfold ratio; positivity
  have hc (v : ℕ) (hv : 0<v) (c : ℝ) (hc0 : 0≤c) :
      c*ratio z v*phaseRatio z v/den z v ≤
      c*highRatio l u v*phaseRatio l v/lowerDen l u v := by
    exact fraction_upper _ _ _ _ _ _ _ hc0 (hr v)
      (phaseRatio_cell l z hl hlz hz1 v).1
      (ratio_cell l z u hl hlz hzu v).2
      (phaseRatio_cell l z hl hlz hz1 v).2
      (lowerDen_pos l u hl hlu hu1 v hv) (lowerDen_le l z u hl hlz hzu v)
  have hq := fraction_upper (1:ℝ) (ratio z w) (highRatio l u w)
    (z*ratio z w) (u*highRatio l u w) (den z w) (lowerDen l u w)
    (by norm_num) (hr w) (mul_nonneg hz (hr w))
    (ratio_cell l z u hl hlz hzu w).2
    (mul_le_mul hzu (ratio_cell l z u hl hlz hzu w).2 (hr w) (hz.trans hzu))
    (lowerDen_pos l u hl hlu hu1 w hw) (lowerDen_le l z u hl hlz hzu w)
  constructor
  · exact mul_le_mul_of_nonneg_left (max_le_max
      (hc w hw 2 (by norm_num)) (hc (2*w) (by omega) 8 (by norm_num))) (sq_nonneg _)
  · unfold qRow upperQuartic
    calc
      _ = (w:ℝ)^3*(1*ratio z w*(z*ratio z w)/den z w) := by ring
      _ ≤ (w:ℝ)^3*(1*highRatio l u w*(u*highRatio l u w)/lowerDen l u w) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by ring

theorem continuous_angular_costs (d : ℕ) (l z u : ℝ) (hd : 6≤d)
    (hl : 0≤l) (hlz : l≤z) (hzu : z≤u) (hu1 : u≤1/3) :
    (∑ i ∈ range d, jRow z (W i)) ≤
      (∑ i ∈ range 6, upperCubic l u (W i))+1/10^12 ∧
    (∑ i ∈ range d, qRow z (W i)) ≤
      (∑ i ∈ range 6, upperQuartic l u (W i))+1/10^12 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Finset.sum_range_add,Finset.sum_range_add]
  have ht := deterministic_tail z (hl.trans hlz) (hzu.trans hu1) n
  constructor
  · apply add_le_add _ ht.2.1
    exact Finset.sum_le_sum (fun i _ =>
      (angular_rows_cell l z u hl hlz hzu hu1 (W i) (by unfold W; positivity)).1)
  · apply add_le_add _ ht.2.2
    exact Finset.sum_le_sum (fun i _ =>
      (angular_rows_cell l z u hl hlz hzu hu1 (W i) (by unfold W; positivity)).2)

/-- All costs refer to actual floor capacities and a single physical interval. -/
theorem continuous_source_budgets (d m : ℕ) (l z u : ℝ) (hd : 6≤d)
    (hl : 0≤l) (hlz : l≤z) (hzu : z≤u) (hu1 : u≤1/3) :
    actualJ d m z ≤ ((m:ℝ)*z)*
      ((∑ i ∈ range 6, upperCubic l u (W i))+1/10^12) ∧
    actualQ d m z ≤ ((m:ℝ)*z)*
      ((∑ i ∈ range 6, upperQuartic l u (W i))+1/10^12) := by
  have hz := hl.trans hlz
  have hz1 := hzu.trans hu1
  have H := continuous_angular_costs d l z u hd hl hlz hzu hu1
  have hp (w : ℕ) : 0≤phaseRatio z w :=
    (phaseRatio_cell z z hz le_rfl (by linarith only [hz1]) w).1
  have hd0 (w : ℕ) (hw : 0<w) : 0≤den z w := by
    linarith only [den_ge z hz hz1 w hw]
  have hr (w : ℕ) : 0≤ratio z w := by unfold ratio; positivity
  have hJ (i : ℕ) : 0≤jRow z (W i) := by
    have hw : 0<W i := by unfold W; positivity
    unfold jRow
    apply mul_nonneg (sq_nonneg _)
    exact (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hr _)) (hp _))
      (hd0 _ hw)).trans (le_max_left _ _)
  have hQ (i : ℕ) : 0≤qRow z (W i) := by
    unfold qRow
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hr _))
      (mul_nonneg hz (hr _))) (hd0 _ (by unfold W; positivity))
  rw [actual_cubic_eq d m z hz,actual_quartic_eq d m z hz]
  exact ⟨(sourceCost_upper jRow d m z hz hJ).trans
      (mul_le_mul_of_nonneg_left H.1 (by positivity)),
    (sourceCost_upper qRow d m z hz hQ).trans
      (mul_le_mul_of_nonneg_left H.2 (by positivity))⟩

end
end Swarm.BBFM7.PolarDyadicBudget
