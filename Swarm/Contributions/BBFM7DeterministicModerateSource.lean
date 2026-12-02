import Swarm.Contributions.BBFM7OuterFourierDamping

open Finset MeasureTheory Set Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.DeterministicModerateSource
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
  have hy0 : 0 ≤ y := hx.trans hxy
  unfold unitV
  apply (div_le_div_iff₀ (by positivity : 0 < (1+x)^2)
    (by positivity : 0 < (1+y)^2)).2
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

def localReserve (M : ℕ) (z t : ℝ) (i : ℕ) : ℝ :=
  let w := strideR i
  if w*t ≤ 2 then
    w/2*(1-w/(M:ℝ)) *
      min (2*unitV (z^(2^i:ℕ))*(1-(t*w/2)^2/6)^2)
          (4*unitV ((z^(2^i:ℕ))^2)*(1-(t*w)^2/6)^2)
  else 0

def reserve (M : ℕ) (z t : ℝ) : ℝ := ∑ i ∈ range 9, localReserve M z t i

lemma stride_bounds {i : ℕ} (hi : i < 9) : 0 < strideR i ∧ strideR i ≤ 256 := by
  refine ⟨by unfold strideR; positivity, ?_⟩
  unfold strideR
  calc
    (2:ℝ)^i ≤ 2^8 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 256 := by norm_num

/-- The floor loss is paid at the actual lower row endpoint, not by
a fixed row of size 2048. -/
lemma cap_mul_lower (m M i : ℕ) (hM : 2048 ≤ M) (hm : M ≤ m) :
    (m:ℝ)*(1-strideR i/(M:ℝ)) ≤ ((m/2^i:ℕ):ℝ)*strideR i := by
  have hdm := Nat.div_add_mod m (2^i)
  have hmod := Nat.mod_lt m (pow_pos (by norm_num : 0 < (2:ℕ)) i)
  have he : ((m/2^i:ℕ):ℝ)*strideR i+((m%2^i:ℕ):ℝ)=(m:ℝ) := by
    unfold strideR
    exact_mod_cast (by simpa [mul_comm] using hdm : m/2^i*2^i+m%2^i=m)
  have hr : ((m%2^i:ℕ):ℝ)<strideR i := by
    unfold strideR
    exact_mod_cast hmod
  have hm' : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hw : 0 ≤ strideR i := by unfold strideR; positivity
  have hp : strideR i ≤ (m:ℝ)*strideR i/(M:ℝ) := by
    apply (le_div_iff₀ hM').2
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hm' hw
  calc
    _ = (m:ℝ)-(m:ℝ)*strideR i/(M:ℝ) := by ring
    _ ≤ (m:ℝ)-strideR i := sub_le_sub_left hp _
    _ ≤ _ := by linarith only [he,hr]

private lemma unclipped (theta p w : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    clipped theta 1 (p,w) = angular theta (p,w) := by
  unfold clipped
  exact min_eq_left ((angular_le_half theta (p,w) hp0 hp1).trans (by norm_num))

lemma group_lower (m M i : ℕ) (lo z theta t : ℝ) (hM : 2048 ≤ M) (hm : M ≤ m) (hi : i < 9)
    (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (hth : 0 ≤ theta) (htt : theta ≤ t) :
    (m:ℝ)*localReserve M lo t i*theta^2 ≤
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
    change (m:ℝ)*(w/2*(1-w/(M:ℝ))*min A B)*theta^2 ≤ _
    have hcap := cap_mul_lower m M i hM hm
    change (m:ℝ)*(1-w/(M:ℝ)) ≤ ((m/2^i:ℕ):ℝ)*w at hcap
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

lemma group_total_lower (m M d : ℕ) (lo z theta t : ℝ) (lag : ℕ → ℕ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hd : 9 ≤ d+1)
    (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (hth : 0 ≤ theta) (htt : theta ≤ t) :
    (m:ℝ)*reserve M lo t*theta^2 ≤ groupTotal theta 1 (dyadicLayers m d 0 z lag) := by
  rw [group_total_formula, reserve, Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ range 9, ((m/2^i:ℕ):ℝ) *
        min (2*clipped theta 1 (probability (z^(2^i:ℕ)),strideR i))
          (clipped theta 1 (probability ((z^(2^i:ℕ))^2),2*strideR i)) :=
      Finset.sum_le_sum (fun i hi => group_lower m M i lo z theta t hM hm (mem_range.mp hi)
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

/-- The retained-zero bound controls the full modulus, not just the
real part after rotation. The valid factors are the literal Bernoulli
bits of the actual source path. -/
lemma rawProd_norm_le_retained (bs : List (ℝ × ℝ)) (theta : ℝ)
    (hbs : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    ‖rawProd bs theta‖ ≤ retained 0 (factors bs theta) := by
  let fs := factors bs theta
  have hvalid : ∀ a ∈ fs, Valid a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact valid_bernoulli b.1 (b.2*theta) (hbs b hb).1 (hbs b hb).2
  have hv := valid_fold fs hvalid
  have hc : ‖cis (bitsMean bs*theta)‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _
  rw [rawProd_centered, norm_mul, hc, one_mul]
  change ‖(fs.map toComplex).prod‖ ≤ retained 0 fs
  rw [← complex_fold, ← damp_fold]
  have hs : ‖toComplex (RetainedFourier.fold fs)‖^2 =
      (RetainedFourier.fold fs).re^2+(RetainedFourier.fold fs).im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (RetainedFourier.fold fs).re*(RetainedFourier.fold fs).re+
      (RetainedFourier.fold fs).im*(RetainedFourier.fold fs).im=
        (RetainedFourier.fold fs).re^2+(RetainedFourier.fold fs).im^2
    ring
  have h := abs_le_of_sq_le_sq (hs.trans_le hv.2.1) hv.1
  simpa only [abs_of_nonneg (norm_nonneg _)] using h

/-- Literal source modulus, at every supported path. The lower row
endpoint M can vary over the four continuous certificate bands. -/
theorem actual_modulus_allpath (m M d : ℕ) (lo z theta a : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hd : 9 ≤ d+1)
    (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (ht : 0 ≤ theta) (hta : theta ≤ a)
    (lag : ℕ → ℕ) (hcap : CapOK (d+1) m lag) :
    ‖charProduct (d+1) m z (centeredPoint z theta) lag‖ ≤
      Real.exp (-(m:ℝ)*reserve M lo a*theta^2) := by
  have hz : 0 ≤ z := hlo.trans hlz
  have hlag : ∀ i ≤ d, lag i ≤ m/2^i := fun i hi =>
    hcap i (Nat.lt_succ_of_le hi)
  have hraw := rawProd_path (d+1) m z 1 theta lag hz hcap
  simp only [one_mul] at hraw
  change rawProd (actualBits (d+1) m z lag) theta = _ at hraw
  rw [← hraw, actualBits_dyadic]
  let ls := dyadicLayers m d 0 z lag
  have hbs := path_probs ls (dyadic_layers_ok m d 0 z lag hz hz1 hlag (Nat.zero_le _))
  have hnorm := rawProd_norm_le_retained (pathBits ls) theta hbs
  have hD := dyadic_allpath_damping m d 0 z lag hz hz1 hlag (Nat.zero_le _) theta 1
    (by norm_num) 0
  simp only [Nat.cast_zero, add_zero, zero_mul] at hD
  have hg := group_total_lower m M d lo z theta a lag hM hm hd hlo hlz hz1 ht hta
  exact hnorm.trans (hD.trans (Real.exp_le_exp.mpr (by linarith only [hg])))

/-- The actual clipped adverse phase payoff is bounded with a single
deterministic rate. No good-event mask, marginal tail probability,
independent lag distribution, or angular MGF is needed. -/
theorem actual_clipped_payment (m M d : ℕ) (lo z theta a : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hd : 9 ≤ d+1)
    (hlo : 0 ≤ lo) (hlz : lo ≤ z) (hz1 : z ≤ 1)
    (ht : 0 ≤ theta) (hta : theta ≤ a)
    (P : (ℕ → ℕ) → ℝ) (hp : ∀ l, CapOK (d+1) m l → 0 ≤ P l) :
    jointExpect (d+1) m m 0 z (fun l =>
      ‖charProduct (d+1) m z (centeredPoint z theta) l‖*min 2 (P l)) ≤
    Real.exp (-(m:ℝ)*reserve M lo a*theta^2) * jointExpect (d+1) m m 0 z P := by
  have hz : 0 ≤ z := hlo.trans hlz
  let E := Real.exp (-(m:ℝ)*reserve M lo a*theta^2)
  have h := joint_mono_cap (d+1) m m 0 le_rfl z hz _ (fun l => E*P l) (by
    intro l hl
    have hmin : 0 ≤ min 2 (P l) := le_min (by norm_num) (hp l hl)
    have hnorm := actual_modulus_allpath m M d lo z theta a hM hm hd hlo hlz hz1 ht hta l hl
    calc
      _ ≤ E*min 2 (P l) := mul_le_mul_of_nonneg_right hnorm hmin
      _ ≤ E*P l := mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le)
  rw [joint_scale (d+1) m m 0 le_rfl z hz] at h
  exact h

end
#print axioms actual_modulus_allpath
#print axioms actual_clipped_payment
end Swarm.BBFM7.DeterministicModerateSource
