import Swarm.Contributions.BBFM7ActualCenteredBits
import Swarm.Contributions.BBFM7RetainedBernoulli

/-! Recover the merged-root damping instead of throwing it away.
The estimates are on the actual finite path product of #410. No polar
argument, independence of lags, or scalar replay acceptance is assumed. -/

namespace Swarm.BBFM7.RecoveredReserve
open SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section

def v (z : ℝ) : ℝ := variance (probability z)
def cost (z t : ℝ) : ℝ := v z * (1 - Real.cos t)
def mag (z t : ℝ) : ℝ := ‖raw (probability z) t‖

lemma v_eq (z : ℝ) (hz : 0 ≤ z) : v z = z / (1+z)^2 := by
  unfold v variance probability
  field_simp [show 1+z ≠ 0 by linarith]
  ring

lemma v_nn (z : ℝ) (hz : 0 ≤ z) : 0 ≤ v z := by
  rw [v_eq z hz]
  positivity

lemma cost_nn (z t : ℝ) (hz : 0 ≤ z) : 0 ≤ cost z t :=
  mul_nonneg (v_nn z hz) (sub_nonneg.mpr (Real.cos_le_one t))

lemma child_range (z : ℝ) (hz : 0 ≤ z) (h : z ≤ 1/3) : z^2 ≤ 1/3 := by
  nlinarith only [mul_nonneg hz (show 0 ≤ 1-z by linarith), h]

/-- All-angle merge dominance of the actual angular cost. -/
lemma twice_child_v (z : ℝ) (hz : 0 ≤ z) (h : z ≤ 1/3) :
    2*v (z^2) ≤ v z := by
  have h2 := pow_le_pow_left₀ hz h 2
  have h3 := pow_le_pow_left₀ hz h 3
  have hpoly : 2*z*(1+z)^2 ≤ (1+z^2)^2 := by
    nlinarith only [h,h2,h3,sq_nonneg (z^2)]
  have hm := mul_le_mul_of_nonneg_left hpoly hz
  rw [v_eq z hz,v_eq (z^2) (sq_nonneg z)]
  apply (le_div_iff₀ (show 0 < (1+z)^2 by positivity)).2
  calc
    _ = (2*z^2*(1+z)^2)/(1+z^2)^2 := by ring
    _ ≤ _ := (div_le_iff₀ (show 0 < (1+z^2)^2 by positivity)).2
      (by nlinarith only [hm])

lemma child_cost_le (z t : ℝ) (hz : 0 ≤ z) (h : z ≤ 1/3) :
    cost (z^2) (2*t) ≤ 2*cost z t := by
  have hc : 0 ≤ 1-Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hcos : 1-Real.cos (2*t) ≤ 4*(1-Real.cos t) := by
    rw [Real.cos_two_mul]
    nlinarith only [sq_nonneg (1-Real.cos t)]
  have h1 := mul_le_mul_of_nonneg_left hcos (v_nn (z^2) (sq_nonneg z))
  have h2 := mul_le_mul_of_nonneg_right (twice_child_v z hz h) hc
  unfold cost
  nlinarith only [h1,h2]

lemma mag_sq (z t : ℝ) : mag z t ^ 2 = 1-2*cost z t := by
  rw [mag,Complex.sq_norm,Complex.normSq_apply]
  simp only [raw,Complex.add_re,Complex.sub_re,Complex.one_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,zero_mul,sub_zero,
    cis_re,Complex.add_im,Complex.sub_im,Complex.one_im,
    Complex.mul_im,zero_add,add_zero,cis_im]
  unfold cost v variance
  linear_combination (probability z)^2*(Real.sin_sq_add_cos_sq t)

private lemma square_order (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn)
    (add_pos_of_pos_of_nonneg (hb.trans_lt hn) hb)
  nlinarith only [h,hp]

lemma mag_exp (z t : ℝ) : mag z t ≤ Real.exp (-cost z t) := by
  apply square_order _ _ (norm_nonneg _) (Real.exp_pos _).le
  change mag z t ^ 2 ≤ Real.exp (-cost z t)^2
  rw [mag_sq,pow_two,← Real.exp_add]
  linarith only [Real.add_one_le_exp (-cost z t + -cost z t)]

lemma mag_pow_exp (z t : ℝ) (n : ℕ) :
    mag z t ^ n ≤ Real.exp (-(n:ℝ)*cost z t) := by
  have h := pow_le_pow_left₀ (show 0≤mag z t from norm_nonneg _) (mag_exp z t) n
  rw [← Real.exp_nat_mul] at h
  simpa only [mul_neg,neg_mul] using h

lemma raw_append_norm (a b : List (ℝ × ℝ)) (theta : ℝ) :
    ‖rawProd (a++b) theta‖ = ‖rawProd a theta‖ * ‖rawProd b theta‖ := by
  simp only [rawProd,List.map_append,List.prod_append,norm_mul]

lemma layer_norm (m l : ℕ) (z w theta : ℝ) :
    ‖rawProd (layerBits ⟨m,l,0,z,w⟩) theta‖ =
      mag z (w*theta)^(2*(m-l))*mag (z^2) (2*(w*theta))^l := by
  simp only [rawProd,layerBits,Nat.sub_zero,List.map_append,
    List.prod_append,List.map_replicate,List.prod_replicate,norm_mul,norm_pow,mag]
  rw [show 2*w*theta=2*(w*theta) by ring]

lemma layer_exp (m l : ℕ) (z w theta : ℝ) (hl : l ≤ m) :
    ‖rawProd (layerBits ⟨m,l,0,z,w⟩) theta‖ ≤
      Real.exp (-(2*((m:ℝ)-(l:ℝ))*cost z (w*theta)+(l:ℝ)*cost (z^2) (2*(w*theta)))) := by
  rw [layer_norm]
  calc
    _ ≤ Real.exp (-((2*(m-l):ℕ):ℝ)*cost z (w*theta)) *
        Real.exp (-(l:ℝ)*cost (z^2) (2*(w*theta))) :=
      mul_le_mul (mag_pow_exp z (w*theta) (2*(m-l)))
        (mag_pow_exp (z^2) (2*(w*theta)) l) (pow_nonneg (norm_nonneg _) _)
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      push_cast [Nat.cast_sub hl]
      congr 1
      ring

lemma layer_exp_merged (m l : ℕ) (z w theta : ℝ) (hl : l ≤ m)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    ‖rawProd (layerBits ⟨m,l,0,z,w⟩) theta‖ ≤
      Real.exp (-(m:ℝ)*cost (z^2) (2*(w*theta))) := by
  apply (layer_exp m l z w theta hl).trans
  apply Real.exp_le_exp.mpr
  have hlr : (l:ℝ) ≤ m := by exact_mod_cast hl
  have hm := mul_nonneg (sub_nonneg.mpr hlr)
    (sub_nonneg.mpr (child_cost_le z (w*theta) hz hz'))
  nlinarith only [hm]

/-- Exact minimum angular reserve over *every* possible child lag
at each level. There is no minimum of two approximated cost branches. -/
def mergedReserve : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | d+1, m, z, t => (m:ℝ)*cost (z^2) (2*t) +
      mergedReserve d (m/2) (z^2) (2*t)

lemma mergedReserve_nn (d m : ℕ) (z t : ℝ) (hz : 0 ≤ z) :
    0 ≤ mergedReserve d m z t := by
  induction d generalizing m z t with
  | zero => simp [mergedReserve]
  | succ d ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) (cost_nn _ _ (sq_nonneg z)))
      (ih (m/2) (z^2) (2*t) (sq_nonneg z))

def reserve (d m : ℕ) (z t : ℝ) : ℝ :=
  2*(m:ℝ)*cost z t + mergedReserve d (m/2) (z^2) (2*t)

def rootLoss (z t : ℝ) : ℝ := 2*cost z t-cost (z^2) (2*t)

theorem literal_child_reserve (d m : ℕ) (z w theta : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) (h : CapOK d m lag) :
    ‖rawProd (pathBits (layers d m z w lag)) theta‖ ≤
      Real.exp (-mergedReserve d m z (w*theta)) := by
  induction d generalizing m z w lag with
  | zero => simp [mergedReserve,layers,pathBits,rawProd]
  | succ d ih =>
    have hl : lag 0 ≤ m := by simpa using h 0 (by omega)
    rw [layers,pathBits,raw_append_norm]
    calc
      _ ≤ Real.exp (-(m:ℝ)*cost (z^2) (2*(w*theta))) *
          Real.exp (-mergedReserve d (m/2) (z^2) ((2*w)*theta)) :=
        mul_le_mul (layer_exp_merged m (lag 0) z w theta hl hz hz')
          (ih (m/2) (z^2) (2*w) (fun i => lag (i+1)) (sq_nonneg z)
            (child_range z hz hz') (cap_tail d m lag h))
          (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add,mergedReserve,show 2*w*theta=2*(w*theta) by ring]
        congr 1
        ring

/-- The root merge term is kept, rather than omitted from the absolute
envelope. This holds at every real angle for the literal joint path. -/
theorem literal_root_reserve (d m : ℕ) (z theta : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) (h : CapOK (d+1) m lag) :
    ‖charProduct (d+1) m z (centeredPoint z theta) lag‖ ≤
      Real.exp (-reserve d m z theta+(lag 0:ℝ)*rootLoss z theta) := by
  have hl : lag 0 ≤ m := by simpa using h 0 (by omega)
  have hp := rawProd_path (d+1) m z 1 theta lag hz h
  simp only [one_mul] at hp
  rw [← hp,layers,pathBits,raw_append_norm]
  calc
    _ ≤ Real.exp (-(2*((m:ℝ)-(lag 0:ℝ))*cost z (1*theta)+
        (lag 0:ℝ)*cost (z^2) (2*(1*theta)))) *
        Real.exp (-mergedReserve d (m/2) (z^2) ((2*1)*theta)) :=
      mul_le_mul (layer_exp m (lag 0) z 1 theta hl)
        (literal_child_reserve d (m/2) (z^2) (2*1) theta
          (fun i => lag (i+1)) (sq_nonneg z) (child_range z hz hz')
          (cap_tail d m lag h)) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      simp only [one_mul,mul_one,reserve,rootLoss]
      congr 1
      ring

/-- The cutoff loss coefficient keeps 47/24 of the merged variance.
It replaces the old coefficient v(z), with no change to the cutoff. -/
def K (z : ℝ) : ℝ := v z-(47/24:ℝ)*v (z^2)
def q (z : ℝ) : ℝ := 1/(1-K z/16)
def oldQ (z : ℝ) : ℝ := 1/(1-v z/16)

lemma K_bounds (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    0 ≤ K z ∧ K z ≤ v z := by
  have hv := twice_child_v z hz hz'
  have hc := v_nn (z^2) (sq_nonneg z)
  unfold K
  constructor <;> linarith only [hv,hc]

lemma v_le_quarter (z : ℝ) : v z ≤ 1/4 :=
  variance_quarter' (probability z)

lemma rootLoss_bound (z theta : ℝ) (hz : 0 ≤ z) (_hz' : z ≤ 1/3)
    (ht : 0 ≤ theta) (hta : theta ≤ 1/4) :
    rootLoss z theta ≤ K z*theta^2 := by
  have h0 := mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x := theta)) (v_nn z hz)
  have hsq := pow_le_pow_left₀ ht hta 2
  have h4 := mul_le_mul_of_nonneg_right hsq (sq_nonneg theta)
  have hc : (47/24:ℝ)*theta^2 ≤ 1-Real.cos (2*theta) := by
    have h := cos_fourth_upper (2*theta)
    nlinarith only [h,h4]
  have h1 := mul_le_mul_of_nonneg_left hc (v_nn (z^2) (sq_nonneg z))
  unfold rootLoss cost K
  nlinarith only [h0,h1]

lemma q_comparison (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    1 ≤ q z ∧ q z ≤ oldQ z := by
  obtain ⟨hK0,hK⟩ := K_bounds z hz hz'
  have hv := v_le_quarter z
  have hden : 0 < 1-v z/16 := by linarith
  have hden' : 0 < 1-K z/16 := by linarith
  constructor
  · unfold q
    apply (le_div_iff₀ hden').2
    linarith
  · unfold q oldQ
    exact div_le_div_of_nonneg_left (by norm_num) hden (by linarith)

lemma exp_K_le_q (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    Real.exp (K z/16) ≤ q z := by
  have h := (K_bounds z hz hz').2
  have hv := v_le_quarter z
  have hd : 0 < 1-K z/16 := by linarith
  have he : 1-K z/16 ≤ Real.exp (-(K z/16)) := by
    linarith only [Real.add_one_le_exp (-(K z/16))]
  unfold q
  apply (le_div_iff₀ hd).2
  calc
    _ ≤ Real.exp (K z/16)*Real.exp (-(K z/16)) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

/-- Actual root-weighted angular envelope, uniformly for every depth
and every supported path. The factor q is strictly smaller than the
old one whenever z>0. No moment assumption is needed for this bound. -/
theorem literal_improved_q_envelope (d m : ℕ) (z theta : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz' : z ≤ 1/3) (h : CapOK (d+1) m lag)
    (ht : 0 ≤ theta) (ha : theta ≤ 1/4) :
    ‖charProduct (d+1) m z (centeredPoint z theta) lag‖ ≤
      Real.exp (-reserve d m z theta)*q z^(lag 0) := by
  have hK := (K_bounds z hz hz').1
  have hs := pow_le_pow_left₀ ht ha 2
  have hmul := mul_le_mul_of_nonneg_left hs hK
  have hloss : rootLoss z theta ≤ K z/16 := by
    linarith only [rootLoss_bound z theta hz hz' ht ha,hmul]
  have hexp := (Real.exp_le_exp.mpr hloss).trans (exp_K_le_q z hz hz')
  have hp := pow_le_pow_left₀ (Real.exp_pos (rootLoss z theta)).le hexp (lag 0)
  rw [← Real.exp_nat_mul] at hp
  calc
    _ ≤ Real.exp (-reserve d m z theta+(lag 0:ℝ)*rootLoss z theta) :=
      literal_root_reserve d m z theta lag hz hz' h
    _ = Real.exp (-reserve d m z theta)*
        Real.exp ((lag 0:ℝ)*rootLoss z theta) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

/-- New q preserves the geometric root MGF's convergence condition. -/
theorem root_ratio_lt_one (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1/3) :
    (1-2*v z)*q z < 1 := by
  have hv : 0 < v z := by rw [v_eq z hz.le]; positivity
  have hK := (K_bounds z hz.le hz').2
  have hv' := v_le_quarter z
  have hden : 0 < 1-K z/16 := by linarith
  unfold q
  rw [mul_one_div]
  apply (div_lt_iff₀ hden).2
  linarith only [hv,hK]

end
end Swarm.BBFM7.RecoveredReserve

#print axioms Swarm.BBFM7.RecoveredReserve.literal_root_reserve
#print axioms Swarm.BBFM7.RecoveredReserve.literal_improved_q_envelope
#print axioms Swarm.BBFM7.RecoveredReserve.root_ratio_lt_one
