import Swarm.Contributions.BBFM7OuterFourierDamping

open Finset MeasureTheory Set Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.TangentOuterArc
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve

noncomputable section

def unitV (x : ℝ) : ℝ := x / (1+x)^2

lemma unitV_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ unitV x := by
  unfold unitV
  positivity

lemma unitV_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    unitV x ≤ unitV y := by
  unfold unitV
  apply (div_le_div_iff₀ (pow_pos (by linarith : 0 < 1+x) 2)
    (pow_pos (by linarith : 0 < 1+y) 2)).2
  have hy0 : 0 ≤ y := hx.trans hxy
  have hprod : x*y ≤ 1 := (mul_le_mul hxy hy hy0 hy0).trans (by simpa using hy)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)]

lemma unitV_le {x : ℝ} (hx : 0 ≤ x) : unitV x ≤ x := by
  unfold unitV
  apply (div_le_iff₀ (by positivity : 0 < (1+x)^2)).2
  nlinarith only [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]

/-- Cubic sine, applied at the half-angle, supplies a uniform bound on a
whole slab; t is its upper endpoint, not a sampled frequency. -/
lemma angular_chord {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (ht : t ≤ 2) :
    2*x^2*(1-t^2/6)^2 ≤ 1-Real.cos (2*x) := by
  have ht0 : 0 ≤ t := hx.trans hxt
  have ht2 : t^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ 2+t)]
  have hfac : 0 ≤ 1-t^2/6 := by linarith
  have hsq : x^2 ≤ t^2 := (sq_le_sq₀ hx ht0).2 hxt
  have hs := Real.sin_ge_sub_cube hx
  have hlow : x*(1-t^2/6) ≤ Real.sin x := by
    nlinarith only [hs, mul_nonneg hx (sub_nonneg.mpr hsq)]
  have hs0 : 0 ≤ x*(1-t^2/6) := mul_nonneg hx hfac
  have hss := (sq_le_sq₀ hs0 (hs0.trans hlow)).2 hlow
  rw [Real.cos_two_mul_eq_one_sub]
  nlinarith only [hss]

def strideR (i : ℕ) : ℝ := (2:ℝ)^i

def localReserve (z t : ℝ) (i : ℕ) : ℝ :=
  let w := strideR i
  if w*t ≤ 2 then
    w/2*(1-w/2048) *
      min (2*unitV (z^(2^i:ℕ))*(1-(t*w/2)^2/6)^2)
          (4*unitV ((z^(2^i:ℕ))^2)*(1-(t*w)^2/6)^2)
  else 0

def reserve (z t : ℝ) : ℝ := ∑ i ∈ range 9, localReserve z t i

def varUpper (z : ℝ) : ℝ :=
  (∑ i ∈ range 9, 2*strideR i*unitV (z^(2^i:ℕ))) + 1/10^12

lemma stride_bounds {i : ℕ} (hi : i < 9) : 0 < strideR i ∧ strideR i ≤ 256 := by
  refine ⟨by unfold strideR; positivity, ?_⟩
  unfold strideR
  calc
    (2:ℝ)^i ≤ 2^8 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 256 := by norm_num

lemma localReserve_nonneg {z t : ℝ} (hz : 0 ≤ z) {i : ℕ} (hi : i < 9) :
    0 ≤ localReserve z t i := by
  unfold localReserve
  dsimp only
  split_ifs
  · have hw := stride_bounds hi
    have hf : 0 ≤ 1-strideR i/2048 := by linarith [hw.2]
    exact mul_nonneg (mul_nonneg (div_nonneg hw.1.le (by norm_num)) hf)
      (le_min (mul_nonneg (mul_nonneg (by norm_num) (unitV_nonneg (pow_nonneg hz _))) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (unitV_nonneg (pow_nonneg (pow_nonneg hz _) _))) (sq_nonneg _)))
  · exact le_rfl

lemma cap_mul_lower (m i : ℕ) (hm : 2048 ≤ m) :
    (m:ℝ)*(1-strideR i/2048) ≤ ((m/2^i:ℕ):ℝ)*strideR i := by
  have hdm := Nat.div_add_mod m (2^i)
  have hmod := Nat.mod_lt m (pow_pos (by norm_num : 0 < (2:ℕ)) i)
  have he : ((m/2^i:ℕ):ℝ)*strideR i+((m%2^i:ℕ):ℝ)=(m:ℝ) := by
    unfold strideR
    exact_mod_cast (by simpa [mul_comm] using hdm : m/2^i*2^i+m%2^i=m)
  have hr : ((m%2^i:ℕ):ℝ)<strideR i := by
    unfold strideR
    exact_mod_cast hmod
  have hm' : 2048 ≤ (m:ℝ) := by exact_mod_cast hm
  have hw : 0 ≤ strideR i := by unfold strideR; positivity
  nlinarith only [he, hr, mul_nonneg hw (show 0 ≤ (m:ℝ)-2048 by linarith)]

private lemma unclipped (theta p w : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    clipped theta 1 (p,w) = angular theta (p,w) := by
  unfold clipped
  exact min_eq_left ((angular_le_half theta (p,w) hp0 hp1).trans (by norm_num))

lemma group_lower (m i : ℕ) (lo z theta t : ℝ) (hm : 2048 ≤ m) (hi : i < 9)
    (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (hth : 0 ≤ theta) (htt : theta ≤ t) :
    (m:ℝ)*localReserve lo t i*theta^2 ≤
      ((m/2^i:ℕ):ℝ) *
        min (2*clipped theta 1 (probability (z^(2^i:ℕ)),strideR i))
          (clipped theta 1 (probability ((z^(2^i:ℕ))^2),2*strideR i)) := by
  let w := strideR i
  let x := lo^(2^i:ℕ)
  let y := z^(2^i:ℕ)
  have hz0 : 0 ≤ z := hlo.trans hlz
  have hw := (stride_bounds hi).1
  have hxy : x ≤ y := pow_le_pow_left₀ hlo hlz _
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hy1 : y ≤ 1 := pow_le_one₀ hz0 hz1
  have hys1 : y^2 ≤ 1 := pow_le_one₀ hy0 hy1
  have hv1 := unitV_mono hx0 hxy hy1
  have hv2 := unitV_mono (sq_nonneg x) ((sq_le_sq₀ hx0 hy0).2 hxy) hys1
  have hp1 := probability_bounds y hy0
  have hp2 := probability_bounds (y^2) (sq_nonneg y)
  unfold localReserve
  dsimp only
  split_ifs with hwt
  · let A := 2*unitV x*(1-(t*w/2)^2/6)^2
    let B := 4*unitV (x^2)*(1-(t*w)^2/6)^2
    have hA : 0 ≤ A := by
      exact mul_nonneg (mul_nonneg (by norm_num) (unitV_nonneg hx0)) (sq_nonneg _)
    have hB : 0 ≤ B := by
      exact mul_nonneg (mul_nonneg (by norm_num) (unitV_nonneg (sq_nonneg x))) (sq_nonneg _)
    have hwt' : w*t ≤ 2 := hwt
    have hangle1 := angular_chord (x:=w*theta/2) (t:=t*w/2)
      (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left htt hw.le]) (by nlinarith)
    have hangle2 := angular_chord (x:=w*theta) (t:=t*w)
      (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left htt hw.le]) (by linarith)
    rw [show 2*(w*theta/2)=w*theta by ring] at hangle1
    rw [show 2*(w*theta)=2*w*theta by ring] at hangle2
    have hpay1 : w^2*theta^2/2*A ≤ 2*clipped theta 1 (probability y,w) := by
      rw [unclipped theta _ _ hp1.1 hp1.2, angular, logistic_variance y hy0]
      dsimp [A, unitV] at hv1 ⊢
      have h1 := mul_le_mul_of_nonneg_left hv1
        (show 0 ≤ w^2*theta^2*(1-(t*w/2)^2/6)^2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hangle1 (unitV_nonneg hy0)
      dsimp [unitV] at h2
      linarith only [h1, h2]
    have hpay2 : w^2*theta^2/2*B ≤ clipped theta 1 (probability (y^2),2*w) := by
      rw [unclipped theta _ _ hp2.1 hp2.2, angular, logistic_variance (y^2) (sq_nonneg y)]
      dsimp [B, unitV] at hv2 ⊢
      have h1 := mul_le_mul_of_nonneg_left hv2
        (show 0 ≤ 2*w^2*theta^2*(1-(t*w)^2/6)^2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hangle2 (unitV_nonneg (sq_nonneg y))
      dsimp [unitV] at h2
      linarith only [h1, h2]
    have hpay : w^2*theta^2/2*min A B ≤
        min (2*clipped theta 1 (probability y,w))
          (clipped theta 1 (probability (y^2),2*w)) := by
      apply le_min
      · exact (mul_le_mul_of_nonneg_left (min_le_left A B) (by positivity)).trans hpay1
      · exact (mul_le_mul_of_nonneg_left (min_le_right A B) (by positivity)).trans hpay2
    change (m:ℝ)*(w/2*(1-w/2048)*min A B)*theta^2 ≤ _
    have hcap := cap_mul_lower m i hm
    change (m:ℝ)*(1-w/2048) ≤ ((m/2^i:ℕ):ℝ)*w at hcap
    calc
      _ ≤ ((m/2^i:ℕ):ℝ)*(w^2*theta^2/2*min A B) := by
        have hh := mul_le_mul_of_nonneg_right hcap
          (show 0 ≤ w*theta^2/2*min A B by
            exact mul_nonneg (by positivity) (le_min hA hB))
        linarith only [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg _)
  · simp only [mul_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _)
      (le_min (mul_nonneg (by norm_num) (clipped_nonneg _ _ (by norm_num) _ hp1.1 hp1.2))
        (clipped_nonneg _ _ (by norm_num) _ hp2.1 hp2.2))

private lemma sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma group_total_formula (m d : ℕ) (z theta : ℝ) (lag : ℕ → ℕ) :
    groupTotal theta 1 (dyadicLayers m d 0 z lag) =
      ∑ i ∈ range (d+1), ((m/2^i:ℕ):ℝ) *
        min (2*clipped theta 1 (probability (z^(2^i:ℕ)),strideR i))
          (clipped theta 1 (probability ((z^(2^i:ℕ))^2),2*strideR i)) := by
  unfold groupTotal dyadicLayers
  rw [List.map_map, sum_map_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [Function.comp_apply, groupPay, strideR]

lemma group_total_lower (m d : ℕ) (lo z theta t : ℝ) (lag : ℕ → ℕ)
    (hm : 2048 ≤ m) (hd : 9 ≤ d+1)
    (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (hth : 0 ≤ theta) (htt : theta ≤ t) :
    (m:ℝ)*reserve lo t*theta^2 ≤ groupTotal theta 1 (dyadicLayers m d 0 z lag) := by
  rw [group_total_formula, reserve, Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ range 9, ((m/2^i:ℕ):ℝ) *
        min (2*clipped theta 1 (probability (z^(2^i:ℕ)),strideR i))
          (clipped theta 1 (probability ((z^(2^i:ℕ))^2),2*strideR i)) :=
      Finset.sum_le_sum (fun i hi => group_lower m i lo z theta t hm (mem_range.mp hi)
        hlo hlz hz1 hth htt)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd)
      intro i _ _
      have hz0 : 0 ≤ z := hlo.trans hlz
      have hp := probability_bounds (z^(2^i:ℕ)) (by positivity)
      have hq := probability_bounds ((z^(2^i:ℕ))^2) (by positivity)
      exact mul_nonneg (Nat.cast_nonneg _)
        (le_min (mul_nonneg (by norm_num) (clipped_nonneg _ _ (by norm_num) _ hp.1 hp.2))
          (clipped_nonneg _ _ (by norm_num) _ hq.1 hq.2))

/-- Centered product rotation is bounded by retained-zero damping. -/
lemma rotated_le_retained (bs : List (ℝ × ℝ)) (theta phi : ℝ)
    (hbs : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    |Real.cos phi * ((bs.map (fun a => toComplex (bernoulli a.1 (a.2*theta)))).prod).re -
      Real.sin phi * ((bs.map (fun a => toComplex (bernoulli a.1 (a.2*theta)))).prod).im| ≤
      retained 0 (bs.map (fun a => bernoulli a.1 (a.2*theta))) := by
  let fs := bs.map (fun a => bernoulli a.1 (a.2*theta))
  have hvalid : ∀ f ∈ fs, Valid f := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact valid_bernoulli a.1 (a.2*theta) (hbs a ha).1 (hbs a ha).2
  have hv := valid_fold fs hvalid
  have he : bs.map (fun a => toComplex (bernoulli a.1 (a.2*theta))) = fs.map toComplex := by
    dsimp [fs]; rw [List.map_map]; rfl
  rw [he, ← complex_fold, ← damp_fold]
  change |Real.cos phi*(RetainedFourier.fold fs).re -
    Real.sin phi*(RetainedFourier.fold fs).im| ≤ (RetainedFourier.fold fs).damp
  have hcs : (Real.cos phi*(RetainedFourier.fold fs).re -
      Real.sin phi*(RetainedFourier.fold fs).im)^2 ≤
      (RetainedFourier.fold fs).re^2+(RetainedFourier.fold fs).im^2 := by
    nlinarith only [sq_nonneg (Real.cos phi*(RetainedFourier.fold fs).im +
      Real.sin phi*(RetainedFourier.fold fs).re),
      congrArg (fun x => x*((RetainedFourier.fold fs).re^2+(RetainedFourier.fold fs).im^2))
        (Real.cos_sq_add_sin_sq phi)]
  exact abs_le_of_sq_le_sq (hcs.trans hv.2.1) hv.1

/-- Literal q=0 source, not a pathwise moment or independent-lag model.
All k and all frequencies up to the slab endpoint are covered. -/
theorem moderate_slab_phase (m k : ℕ) (lo z theta t : ℝ)
    (hm : 2048 ≤ m) (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (hth : 0 ≤ theta) (htt : theta ≤ t) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-(m:ℝ)*reserve lo t*theta^2) := by
  let d := Nat.log 2 m
  have hz0 : 0 ≤ z := hlo.trans hlz
  have hd : m < 2^(d+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hd9 : 9 ≤ d+1 := by
    by_contra! h
    have hdlt : d < 8 := by omega
    interval_cases d <;> norm_num at hd <;> omega
  let B := Real.exp (-(m:ℝ)*reserve lo t*theta^2)
  have hpath : ∀ lag, CapOK (d+1) m lag →
      |(centerFactor k theta * charProduct (d+1) m z (centeredPoint z theta) lag).re| ≤ B := by
    intro lag hc
    have hlag : ∀ i ≤ d, lag i ≤ m/2^i := fun i hi => hc i (Nat.lt_succ_of_le hi)
    have hbs : ∀ a ∈ actualBits (d+1) m z lag, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
      rw [actualBits_dyadic]
      exact path_probs _ (dyadic_layers_ok m d 0 z lag hz0 hz1 hlag (Nat.zero_le _))
    have hr := rotated_le_retained (actualBits (d+1) m z lag) theta
      ((bitsMean (actualBits (d+1) m z lag)-(k:ℝ))*theta) hbs
    have hre : |(centerFactor k theta * charProduct (d+1) m z (centeredPoint z theta) lag).re| ≤
        retained 0 ((actualBits (d+1) m z lag).map (fun a => bernoulli a.1 (a.2*theta))) := by
      rw [actual_rotated (d+1) m z theta k lag hz0 hc]
      unfold rotated factors
      rw [List.map_map]
      exact hr
    rw [actualBits_dyadic] at hre
    have hD := dyadic_allpath_damping m d 0 z lag hz0 hz1 hlag (Nat.zero_le _) theta 1
      (by norm_num) 0
    simp only [Nat.cast_zero, add_zero, zero_mul] at hD
    have hg := group_total_lower m d lo z theta t lag hm hd9 hlo hlz hz1 hth htt
    exact hre.trans (hD.trans (Real.exp_le_exp.mpr (by linarith only [hg])))
  rw [← jointPhase_eq (d+1) m hd z hz0 k theta, jointPhase]
  have hhi := joint_mono_cap (d+1) m m 0 le_rfl z hz0 _ (fun _ => B)
    (fun lag hc => (le_abs_self _).trans (hpath lag hc))
  have hlo' := joint_mono_cap (d+1) m m 0 le_rfl z hz0 (fun _ => -B) _
    (fun lag hc => (abs_le.mp (hpath lag hc)).1)
  rw [joint_const (d+1) m m 0 le_rfl z hz0 B] at hhi
  rw [joint_const (d+1) m m 0 le_rfl z hz0 (-B)] at hlo'
  exact abs_le.mpr ⟨hlo',hhi⟩

end
end Swarm.BBFM7.TangentOuterArc
