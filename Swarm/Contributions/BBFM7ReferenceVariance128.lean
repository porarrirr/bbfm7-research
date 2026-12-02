import Swarm.Contributions.BBFM7ReferenceVariance
import Swarm.Contributions.BBFM7SourceTaylorTelescope

/-! The finite logistic difference telescopes exactly. Pay the floor
error by the all-depth quadratic exponential bound, instead of locating
a pivot scale and estimating only two or three reference terms. -/

namespace Swarm.BBFM7.ReferenceVariance
open Finset
open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath
open Swarm.BBFM7.RetainedFourier.SourceTaylor
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private lemma exp_double (x : ℝ) : Real.exp (2*x) = (Real.exp x)^2 := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- An algebraic upper secant at a doubling step, with no derivative.
The ratio of the logistic drop to the reference variance is
(exp(2t)-1)/(exp(2t)+1), which is at most t. -/
theorem logistic_double_drop (t : ℝ) (ht : 0 ≤ t) :
    p t-p (2*t) ≤ t*v t := by
  let E := Real.exp t
  have hE : 0 < E := Real.exp_pos _
  have htan : E^2-1 ≤ t*(1+E^2) := by
    by_cases h1 : 1 ≤ t
    · have hh := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+E^2 by positivity)
      nlinarith only [hh]
    · by_cases h0 : t=0
      · subst t
        norm_num [E]
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
        have he := (Real.exp_lt_two_add_div_two_sub (x := 2*t)
          (mul_pos zero_lt_two htpos) (by linarith : 2*t < 2)).le
        have hh := (le_div_iff₀ (show 0 < 2-2*t by linarith)).mp he
        rw [exp_double] at hh
        change E^2*(2-2*t) ≤ 2+2*t at hh
        nlinarith only [hh]
  have hid : (p t-p (2*t))*(1+E^2) = v t*(E^2-1) := by
    unfold p v
    rw [exp_double]
    change (1/(1+E)-1/(1+E^2))*(1+E^2) =
      (1/(1+E)*(1-1/(1+E)))*(E^2-1)
    have h1 : 1+E ≠ 0 := by positivity
    have h2 : 1+E^2 ≠ 0 := by positivity
    field_simp [h1,h2]
    ring
  have hv := mul_le_mul_of_nonneg_left htan (v_nonneg t ht)
  apply le_of_mul_le_mul_right _ (show 0 < 1+E^2 by positivity)
  nlinarith only [hid,hv]

private lemma capacity_lower' (m i : ℕ) :
    (m:ℝ)-D i ≤ ((m/stride i:ℕ):ℝ)*D i := by
  have hw : 0 < stride i := by unfold stride; positivity
  have he : (m/stride i)*stride i+m%stride i=m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m (stride i)
  have hmod := Nat.mod_lt m hw
  have he' : ((m/stride i:ℕ):ℝ)*D i+((m%stride i:ℕ):ℝ)=(m:ℝ) := by
    unfold D
    exact_mod_cast he
  have hmod' : ((m%stride i:ℕ):ℝ)<D i := by
    unfold D
    exact_mod_cast hmod
  linarith only [he',hmod']

private theorem floor_term (m i : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    2*(m:ℝ)*l*(p (l*D i)-p (l*D (i+1)))-2*scaled 2 l i ≤
      l^2*term m l i := by
  let t := l*D i
  have ht : 0 ≤ t := mul_nonneg hl (D_pos i).le
  have hcap := capacity_lower' m i
  have h := mul_le_mul_of_nonneg_right hcap
    (show 0 ≤ 2*l*t*v t by exact mul_nonneg (by positivity) (v_nonneg t ht))
  have hdrop := mul_le_mul_of_nonneg_left (logistic_double_drop t ht)
    (show 0 ≤ 2*(m:ℝ)*l by positivity)
  have he := mul_le_mul_of_nonneg_left (v_le_decay t)
    (show 0 ≤ 2*t^2 by positivity)
  have hs : scaled 2 l i = t^2*Real.exp (-t) := by
    simp [scaled,t,D_eq]
  rw [hs,D_succ,show l*(2*D i)=2*t by dsimp [t]; ring]
  change 2*(m:ℝ)*l*(p t-p (2*t))-2*(t^2*Real.exp (-t)) ≤ l^2*term m l i
  unfold term
  dsimp [t] at h hdrop he ⊢
  nlinarith only [h,hdrop,he]

private lemma p_telescope (l : ℝ) (d : ℕ) :
    (∑ i ∈ range d, (p (l*D i)-p (l*D (i+1)))) = p l-p (l*D d) := by
  induction d with
  | zero => simp [D_eq]
  | succ d ih =>
    rw [sum_range_succ,ih]
    ring

/-- Floor-sensitive lower bound at arbitrary finite depth, no doubling
search, no cutoff event, no previous-row hypothesis. -/
theorem floor_sensitive_reference (m d : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    2*(m:ℝ)*l*(p l-p (l*D d))-2*(∑ i ∈ range d, scaled 2 l i) ≤
      l^2*Vsum m l d := by
  calc
    _ = ∑ i ∈ range d, (2*(m:ℝ)*l*(p (l*D i)-p (l*D (i+1)))-2*scaled 2 l i) := by
      rw [sum_sub_distrib,← mul_sum,← mul_sum,p_telescope]
    _ ≤ ∑ i ∈ range d, l^2*term m l i := sum_le_sum (fun i _ => floor_term m i l hl)
    _ = _ := by rw [Vsum,mul_sum]

private lemma p_one_lower : (4/15:ℝ) ≤ p 1 := by
  have h := Real.exp_bound' (x := (1:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have he : Real.exp 1 ≤ 11/4 := by linarith
  unfold p
  apply (le_div_iff₀ (show 0 < 1+Real.exp 1 by positivity)).2
  linarith only [he]

private lemma p_ten_upper (t : ℝ) (ht : 10 ≤ t) : p t ≤ 1/1024 := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow := pow_le_pow_left₀ (show 0 ≤ (2:ℝ) by norm_num) h2 10
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  have he : (1024:ℝ) ≤ Real.exp t := hpow.trans (Real.exp_le_exp.mpr ht)
  unfold p
  apply (div_le_iff₀ (show 0 < 1+Real.exp t by positivity)).2
  linarith only [he]

/-- The same literal reference variance as #236, but N=128 suffices
instead of 65536. The bound is proved on the complete finite row. -/
theorem variance_small_lower_128 (m : ℕ) (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1)
    (hn : 128 ≤ (m:ℝ)*l) : (m:ℝ)/(2*l) ≤ V m l := by
  let d := Nat.log 2 m+1
  have hmD : (m:ℝ) < D d := by
    dsimp [d,D,stride]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) m
  have h10 : 10 ≤ l*D d := by
    have h := mul_le_mul_of_nonneg_left hmD.le hl.le
    linarith only [h,hn]
  have hp0 : (4/15:ℝ) ≤ p l := p_one_lower.trans (p_antitone hl1)
  have hpd := p_ten_upper (l*D d) h10
  have hg : (4/15:ℝ)-1/1024 ≤ p l-p (l*D d) := by linarith only [hp0,hpd]
  have hg' := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*(m:ℝ)*l by positivity)
  have hs := floor_sensitive_reference m d l hl.le
  have hsum := sum_scaled_two l hl.le d
  have hb : 2*(m:ℝ)*l*((4/15:ℝ)-1/1024)-2*(50/27) ≤ l^2*V m l := by
    change _ ≤ l^2*Vsum m l d
    linarith only [hs,hg',hsum]
  have hpay := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 2*((4/15:ℝ)-1/1024)-1/2 by norm_num)
  have hnum : (100/27:ℝ) ≤ 128*(2*((4/15:ℝ)-1/1024)-1/2) := by norm_num
  have hfinal : (m:ℝ)*l/2 ≤ l^2*V m l := by
    nlinarith only [hb,hpay,hnum]
  apply (div_le_iff₀ (show 0 < 2*l by positivity)).2
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [hfinal]

/-- The verified tail estimate is independent of N. The stronger floor
lower bound thus makes the existing 49/50 reserve valid at N=128. -/
theorem small_reserve_128 (m : ℕ) (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1)
    (hn : 128 ≤ (m:ℝ)*l) :
    tailV m l (8/l) ≤ V m l/50 := by
  have h := variance_small_tail m l hl
  have hv := variance_small_lower_128 m l hl hl1 hn
  have hv' := (div_le_iff₀ (show 0 < 2*l by positivity)).mp hv
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hnum : 2*((32/3:ℝ)*(3/8)^8) ≤ 1/100 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hnum hm
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [h,hv',hmul]

private lemma payoff_nn (f : ℝ × ℝ → ℝ) (bs : List (ℝ × ℝ))
    (h : ∀ b ∈ bs, 0 ≤ f b) : 0 ≤ payoff f bs := by
  induction bs with
  | nil => simp [payoff]
  | cons a bs ih =>
    change 0 ≤ f a+payoff f bs
    exact add_nonneg (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- Both normalized Taylor moment constants for the actual path list,
with the reference variance premise now discharged by the same floor
capacities, for all depths and valid root deletions. -/
theorem normalized_actual_moments_128 (m d q : ℕ) (t : ℝ) (lag : ℕ → ℕ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hN : 128 ≤ (m:ℝ)*t)
    (hl : ∀ i ≤ d, lag i ≤ m/2^i) (hq : q ≤ 2*(m-lag 0)) :
    let bs := pathBits (dyadicLayers m d q (Real.exp (-t)) lag)
    let B3 := payoff (fun b => b.1*|b.2|^3) bs
    let B4 := payoff (fun b => b.1*|b.2|^4) bs
    (m:ℝ)*t*B3^2 ≤ 188*(V m t)^3 ∧
    (m:ℝ)*t*B4 ≤ 43*(V m t)^2 := by
  dsimp only
  let bs := pathBits (dyadicLayers m d q (Real.exp (-t)) lag)
  let B3 := payoff (fun b => b.1*|b.2|^3) bs
  let B4 := payoff (fun b => b.1*|b.2|^4) bs
  obtain ⟨h3,h4⟩ := small_tilt_moments m d q t lag ht hl hq
  change t^2*B3 ≤ (916/189:ℝ)*(m:ℝ) at h3
  change t^3*B4 ≤ (3382/315:ℝ)*(m:ℝ) at h4
  have hz : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp := path_probs _ (dyadic_layers_ok m d q (Real.exp (-t)) lag
    (Real.exp_nonneg _) hz hl hq)
  have hB3 : 0 ≤ B3 := payoff_nn _ bs (fun b hb =>
    mul_nonneg (hp b hb).1 (pow_nonneg (abs_nonneg _) _))
  have hv := variance_small_lower_128 m t ht ht1 hN
  have hV0 : 0 ≤ V m t := (div_nonneg (Nat.cast_nonneg _) (by positivity)).trans hv
  have hmV : (m:ℝ) ≤ 2*t*V m t := by
    have h := (div_le_iff₀ (show 0 < 2*t by positivity)).mp hv
    linarith only [h]
  change (m:ℝ)*t*B3^2 ≤ 188*(V m t)^3 ∧
    (m:ℝ)*t*B4 ≤ 43*(V m t)^2
  constructor
  · have hs := pow_le_pow_left₀ (mul_nonneg (sq_nonneg t) hB3) h3 2
    have hm := pow_le_pow_left₀ (Nat.cast_nonneg m) hmV 3
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)
    have hh' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (916/189:ℝ)^2 by positivity)
    have hc := mul_le_mul_of_nonneg_right
      (show 8*(916/189:ℝ)^2 ≤ 188 by norm_num)
      (show 0 ≤ t^3*(V m t)^3 by positivity)
    have hfinal : t^3*((m:ℝ)*t*B3^2) ≤ t^3*(188*(V m t)^3) := by
      nlinarith only [hh,hh',hc]
    exact le_of_mul_le_mul_left hfinal (by positivity)
  · have hm := pow_le_pow_left₀ (Nat.cast_nonneg m) hmV 2
    have hh := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg m)
    have hh' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (3382/315:ℝ) by positivity)
    have hc := mul_le_mul_of_nonneg_right
      (show 4*(3382/315:ℝ) ≤ 43 by norm_num)
      (show 0 ≤ t^2*(V m t)^2 by positivity)
    have hfinal : t^2*((m:ℝ)*t*B4) ≤ t^2*(43*(V m t)^2) := by
      nlinarith only [hh,hh',hc]
    exact le_of_mul_le_mul_left hfinal (by positivity)

#print axioms logistic_double_drop
#print axioms floor_sensitive_reference
#print axioms variance_small_lower_128
#print axioms small_reserve_128
#print axioms normalized_actual_moments_128

end
end Swarm.BBFM7.ReferenceVariance
