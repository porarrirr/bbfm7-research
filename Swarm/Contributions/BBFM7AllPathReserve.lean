import Swarm.Contributions.BBFM7GoodPathDamping

/-! Exact angular group minima on every literal dyadic path. Unlike the
good-event reserve, this bound has no probabilistic lag-loss premise.
Clipping the per-bit payment lets the same parameter control omissions
without weakening a group that already fits within that cap. -/

namespace Swarm.BBFM7.RetainedFourier.AllPathReserve

open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath

noncomputable section

def angular (theta : ℝ) (a : ℝ × ℝ) : ℝ :=
  variance a.1 * (1-Real.cos (a.2*theta))

def clipped (theta B : ℝ) (a : ℝ × ℝ) : ℝ :=
  min (angular theta a) B

lemma angular_nonneg (theta : ℝ) (a : ℝ × ℝ)
    (hp : 0 ≤ a.1) (h1 : a.1 ≤ 1) : 0 ≤ angular theta a := by
  unfold angular
  exact mul_nonneg (variance_nonneg' _ hp h1)
    (sub_nonneg.mpr (Real.cos_le_one _))

lemma angular_le_half (theta : ℝ) (a : ℝ × ℝ)
    (hp : 0 ≤ a.1) (h1 : a.1 ≤ 1) : angular theta a ≤ 1/2 := by
  unfold angular
  have h := mul_le_mul_of_nonneg_left
    (show 1-Real.cos (a.2*theta) ≤ 2 by
      linarith [Real.neg_one_le_cos (a.2*theta)])
    (variance_nonneg' _ hp h1)
  linarith only [h,variance_quarter' a.1]

lemma clipped_nonneg (theta B : ℝ) (hB : 0 ≤ B) (a : ℝ × ℝ)
    (hp : 0 ≤ a.1) (h1 : a.1 ≤ 1) : 0 ≤ clipped theta B a := by
  exact le_min (angular_nonneg theta a hp h1) hB

lemma clipped_le (theta B : ℝ) (a : ℝ × ℝ) :
    clipped theta B a ≤ B := min_le_right _ _

lemma factor_clipped (theta B : ℝ) (a : ℝ × ℝ) :
    (bernoulli a.1 (a.2*theta)).damp ≤
      Real.exp (-1 * clipped theta B a) := by
  change Real.exp (-(angular theta a)) ≤ _
  apply Real.exp_le_exp.mpr
  have h : clipped theta B a ≤ angular theta a := min_le_left _ _
  linarith only [h]

def groupPay (theta B : ℝ) (a : Layer) : ℝ :=
  min (2*clipped theta B (probability a.tilt,a.stride))
      (clipped theta B (probability (a.tilt^2),2*a.stride))

def groupTotal (theta B : ℝ) (l : List Layer) : ℝ :=
  (l.map (fun a => (a.cap:ℝ)*groupPay theta B a)).sum

def bitTotal (theta B : ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  (l.map (clipped theta B)).sum

lemma bitTotal_append (theta B : ℝ) (l r : List (ℝ × ℝ)) :
    bitTotal theta B (l++r) = bitTotal theta B l+bitTotal theta B r := by
  simp [bitTotal,List.map_append,List.sum_append]

lemma bitTotal_replicate (theta B : ℝ) (n : ℕ) (a : ℝ × ℝ) :
    bitTotal theta B (List.replicate n a) = (n:ℝ)*clipped theta B a := by
  induction n with
  | zero => simp [bitTotal]
  | succ n ih =>
    rw [List.replicate_succ]
    change clipped theta B a+bitTotal theta B (List.replicate n a) = _
    rw [ih,Nat.cast_succ]
    ring

/-- Each of the cap groups contributes either two original bits or one
merged bit. Pay the smaller of their clipped angular costs, irrespective
of the actual lag. Root deletions cost at most B each. -/
theorem layer_group_payment (theta B : ℝ) (a : Layer) (ha : LayerOK a) :
    (a.cap:ℝ)*groupPay theta B a-(a.deleted:ℝ)*B ≤
      bitTotal theta B (layerBits a) := by
  rcases ha with ⟨hl,hd,hz,hz1,hw,hunit⟩
  let c := clipped theta B (probability a.tilt,a.stride)
  let e := clipped theta B (probability (a.tilt^2),2*a.stride)
  let g := groupPay theta B a
  have hgc : g ≤ 2*c := min_le_left _ _
  have hge : g ≤ e := min_le_right _ _
  have hcB : c ≤ B := clipped_le _ _ _
  have hl' : (a.lag:ℝ) ≤ (a.cap:ℝ) := by exact_mod_cast hl
  have h1 := mul_le_mul_of_nonneg_left hgc (sub_nonneg.mpr hl')
  have h2 := mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg a.lag)
  have h3 := mul_le_mul_of_nonneg_left hcB (Nat.cast_nonneg a.deleted)
  have hcast : ((2*(a.cap-a.lag)-a.deleted:ℕ):ℝ) =
      2*((a.cap:ℝ)-(a.lag:ℝ))-(a.deleted:ℝ) := by
    simp only [Nat.cast_sub hd,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_ofNat]
  rw [layerBits,bitTotal_append,bitTotal_replicate,bitTotal_replicate,hcast]
  change (a.cap:ℝ)*g-(a.deleted:ℝ)*B ≤
    (2*((a.cap:ℝ)-(a.lag:ℝ))-(a.deleted:ℝ))*c+(a.lag:ℝ)*e
  linarith only [h1,h2,h3]

theorem path_group_payment (theta B : ℝ) (l : List Layer)
    (h : ∀ a ∈ l, LayerOK a) :
    groupTotal theta B l-deletedTotal l*B ≤ bitTotal theta B (pathBits l) := by
  induction l with
  | nil => simp [groupTotal,deletedTotal,pathBits,bitTotal]
  | cons a l ih =>
    have hh := layer_group_payment theta B a (h a (by simp))
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [groupTotal,deletedTotal,List.map_cons,List.sum_cons,
      pathBits,bitTotal_append] at *
    linarith only [hh,ht]

/-- Retained product with arbitrary omission count, on the actual
dyadic layer list, uniformly in all allowed lag coordinates.
The exponent can be negative (then the bound is merely conservative). -/
theorem dyadic_allpath_damping (m d q : ℕ) (z : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ i ≤ d, lag i ≤ m/2^i)
    (hq : q ≤ 2*(m-lag 0)) (theta B : ℝ) (hB : 0 ≤ B) (k : ℕ) :
    retained k ((pathBits (dyadicLayers m d q z lag)).map
      (fun a => bernoulli a.1 (a.2*theta))) ≤
      Real.exp (-groupTotal theta B (dyadicLayers m d q z lag)+
        ((q:ℝ)+(k:ℝ))*B) := by
  let layers := dyadicLayers m d q z lag
  have hok := dyadic_layers_ok m d q z lag hz hz1 hl hq
  have hp := path_probs layers hok
  have hpay := path_group_payment theta B layers hok
  have he : deletedTotal layers = (q:ℝ) := dyadic_deleted m d q z lag
  rw [he] at hpay
  have hh := retained_weight_payment (pathBits layers) theta 1 B
    zero_le_one hB (clipped theta B) hp
    (fun a _ => ⟨clipped_le theta B a,factor_clipped theta B a⟩) k
  change retained k ((pathBits layers).map
    (fun a => bernoulli a.1 (a.2*theta))) ≤ _
  apply hh.trans
  apply Real.exp_le_exp.mpr
  change -1*(bitTotal theta B (pathBits layers)-(k:ℝ)*B) ≤ _
  change _ ≤ -groupTotal theta B layers+((q:ℝ)+(k:ℝ))*B
  linarith only [hpay]

/-- The literal log-damping cost of a merged fine bit can dominate
both original bits. The comparison is strict enough at z=1/2; no
numerical grid or lag distribution is involved. -/
lemma logistic_variance (z : ℝ) (hz : 0 ≤ z) :
    variance (probability z) = z/(1+z)^2 := by
  unfold variance probability
  have hd : 1+z ≠ 0 := by linarith
  field_simp [hd]
  <;> ring

theorem child_variance_two_thirds (z : ℝ) (hz : 1/2 ≤ z) (hz1 : z ≤ 1) :
    (2/3)*variance (probability z) ≤ variance (probability (z^2)) := by
  have hz0 : 0 ≤ z := by linarith
  rw [logistic_variance z hz0,logistic_variance (z^2) (sq_nonneg z)]
  rw [mul_div_assoc]
  apply (div_le_div_iff₀ (show 0 < (1+z)^2 by positivity)
    (show 0 < (1+z^2)^2 by positivity)).2
  have h0 := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2*z+4 by linarith)
  have h1 := mul_nonneg (show 0 ≤ z^3 by positivity) (sub_nonneg.mpr hz1)
  have h2 := mul_nonneg hz0 (show 0 ≤ z^3 by positivity)
  have h3 := mul_nonneg hz0 (show 0 ≤ z^3+2*z^3*(1-z)+2*z^2+3*z-2 by
    nlinarith only [h0,h1,show 0 ≤ z^3 by positivity])
  nlinarith only [h3]

theorem fine_merge_angular (z w theta : ℝ)
    (hz : 1/2 ≤ z) (hz1 : z ≤ 1) (ht : |w*theta| ≤ 1) :
    2*angular theta (probability z,w) ≤
      angular theta (probability (z^2),2*w) := by
  let t := w*theta
  have ht2 : t^2 ≤ 1 := by
    have h := mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ 1+|w*theta| by linarith [abs_nonneg (w*theta)])
    dsimp [t]
    nlinarith only [h,sq_abs (w*theta)]
  have hc : 1/2 ≤ Real.cos t := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := t),ht2]
  have hp := probability_bounds (z^2) (sq_nonneg z)
  have hv := variance_nonneg' _ hp.1 hp.2
  have hratio := child_variance_two_thirds z hz hz1
  have h := mul_nonneg hv (show 0 ≤ 2*Real.cos t-1 by linarith)
  have hm : 2*variance (probability z) ≤
      2*variance (probability (z^2))*(1+Real.cos t) := by
    nlinarith only [hratio,h]
  have hd := mul_le_mul_of_nonneg_right hm
    (sub_nonneg.mpr (Real.cos_le_one t))
  have hc2 : 1-Real.cos (2*t) = 2*(1-Real.cos t)*(1+Real.cos t) := by
    nlinarith only [Real.cos_two_mul t,Real.sin_sq_add_cos_sq t]
  unfold angular
  dsimp only
  rw [show 2*w*theta = 2*t by dsimp [t]; ring,hc2]
  change 2*(variance (probability z)*(1-Real.cos t)) ≤ _
  nlinarith only [hd]

/-- Fine levels whose two-bit reference payment fits within the
omission cap need no lag-loss charge at all. -/
theorem fine_group_full (theta B : ℝ) (a : Layer)
    (hz : 1/2 ≤ a.tilt) (hz1 : a.tilt ≤ 1)
    (ht : |a.stride*theta| ≤ 1)
    (hB : 2*angular theta (probability a.tilt,a.stride) ≤ B) :
    groupPay theta B a =
      2*angular theta (probability a.tilt,a.stride) := by
  have hp := probability_bounds a.tilt (show 0 ≤ a.tilt by linarith)
  have hnn := angular_nonneg theta (probability a.tilt,a.stride) hp.1 hp.2
  have hparent : angular theta (probability a.tilt,a.stride) ≤ B := by
    linarith only [hnn,hB]
  have hchild := fine_merge_angular a.tilt a.stride theta hz hz1 ht
  unfold groupPay clipped
  rw [min_eq_left hparent]
  exact min_eq_left (le_min hchild hB)

/-- The shifted conditional Gaussian comparison, with the exact
lag-independent damping supplied rather than assumed. Keep the
phase cosine on the Gaussian, avoiding an unnecessary phase-square
Taylor payment in the integrated shifted saddle. -/
theorem dyadic_allpath_shifted_error (m d q : ℕ) (z : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ i ≤ d, lag i ≤ m/2^i)
    (hq : q ≤ 2*(m-lag 0)) (theta B phase : ℝ) (hB : 0 ≤ B) :
    let fs := (pathBits (dyadicLayers m d q z lag)).map
      (fun a => bernoulli a.1 (a.2*theta))
    let D := Real.exp (-groupTotal theta B (dyadicLayers m d q z lag)+
      ((q:ℝ)+2)*B)
    |Real.cos phase*((fs.map toComplex).prod).re -
      Real.sin phase*((fs.map toComplex).prod).im -
      Real.cos phase*(fs.map Factor.gauss).prod| ≤
      D*(sumE fs+pairI fs+|phase|*sumI fs) := by
  dsimp only
  let l := pathBits (dyadicLayers m d q z lag)
  let fs := l.map (fun a => bernoulli a.1 (a.2*theta))
  let D := Real.exp (-groupTotal theta B (dyadicLayers m d q z lag)+
    ((q:ℝ)+2)*B)
  have hp := path_probs _ (dyadic_layers_ok m d q z lag hz hz1 hl hq)
  have hvalid : ∀ f ∈ fs, Valid f := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact valid_bernoulli a.1 (a.2*theta) (hp a ha).1 (hp a ha).2
  have h2 : retained 2 fs ≤ D := by
    simpa [fs,l,D] using
      dyadic_allpath_damping m d q z lag hz hz1 hl hq theta B hB 2
  have h1 : retained 1 fs ≤ D := (retained_mono fs hvalid 1).trans h2
  obtain ⟨si,se,sp⟩ := raw_nonneg fs hvalid
  have hh := bernoulli_product_error l theta phase hp
  change |Real.cos phase*((fs.map toComplex).prod).re -
    Real.sin phase*((fs.map toComplex).prod).im -
    Real.cos phase*(fs.map Factor.gauss).prod| ≤ _
  calc
    _ ≤ retained 1 fs*sumE fs+retained 2 fs*pairI fs+
      |Real.sin phase|*(retained 1 fs*sumI fs) := hh
    _ ≤ D*sumE fs+D*pairI fs+|phase|*(D*sumI fs) := by
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_right h1 se)
          (mul_le_mul_of_nonneg_right h2 sp)
      · exact mul_le_mul (Real.abs_sin_le_abs (x := phase))
          (mul_le_mul_of_nonneg_right h1 si)
          (mul_nonneg (retained_nonneg fs hvalid 1) si) (abs_nonneg _)
    _ = D*(sumE fs+pairI fs+|phase|*sumI fs) := by ring

#print axioms dyadic_allpath_damping
#print axioms fine_group_full
#print axioms dyadic_allpath_shifted_error

end
end Swarm.BBFM7.RetainedFourier.AllPathReserve
