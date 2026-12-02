import Swarm.Contributions.BBFM7AllPathReserve

/-! Literal dyadic group maxima for Taylor costs. The same group can
contain two original bits or one merged bit, not both. Charge the maximum
of their costs once, even at the root after deletions. -/

namespace Swarm.BBFM7.RetainedFourier.SourceTaylor
open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath
open Swarm.BBFM7.RetainedFourier.AllPathReserve
noncomputable section

def payoff (f : ℝ × ℝ → ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  (l.map f).sum

lemma payoff_append (f : ℝ × ℝ → ℝ) (l r : List (ℝ × ℝ)) :
    payoff f (l++r) = payoff f l+payoff f r := by
  simp [payoff,List.map_append,List.sum_append]

lemma payoff_replicate (f : ℝ × ℝ → ℝ) (n : ℕ) (a : ℝ × ℝ) :
    payoff f (List.replicate n a) = (n:ℝ)*f a := by
  induction n with
  | zero => simp [payoff]
  | succ n ih =>
    rw [List.replicate_succ]
    change f a+payoff f (List.replicate n a) = _
    rw [ih,Nat.cast_succ]
    ring

def groupMax (f : ℝ × ℝ → ℝ) (a : Layer) : ℝ :=
  max (2*f (probability a.tilt,a.stride))
      (f (probability (a.tilt^2),2*a.stride))

def maxTotal (f : ℝ × ℝ → ℝ) (l : List Layer) : ℝ :=
  (l.map (fun a => (a.cap:ℝ)*groupMax f a)).sum

/-- The exact two-or-one group budget. Root deletion can only improve
this nonnegative payoff. No probability law for lags is needed. -/
theorem layer_payoff_max (f : ℝ × ℝ → ℝ) (a : Layer) (ha : LayerOK a)
    (hf : ∀ b : ℝ × ℝ, 0 ≤ b.1 → b.1 ≤ 1 → 0 ≤ f b) :
    payoff f (layerBits a) ≤ (a.cap:ℝ)*groupMax f a := by
  rcases ha with ⟨hl,hd,hz,hz1,hw,hunit⟩
  let x := f (probability a.tilt,a.stride)
  let y := f (probability (a.tilt^2),2*a.stride)
  let g := groupMax f a
  have hp := probability_bounds a.tilt hz
  have hp2 := probability_bounds (a.tilt^2) (sq_nonneg _)
  have hx : 0 ≤ x := hf _ hp.1 hp.2
  have hy : 0 ≤ y := hf _ hp2.1 hp2.2
  have h1 : 2*x ≤ g := le_max_left _ _
  have h2 : y ≤ g := le_max_right _ _
  have hc : (a.lag:ℝ) ≤ (a.cap:ℝ) := by exact_mod_cast hl
  have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc)
  have hm2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a.lag)
  have hdel := mul_nonneg (Nat.cast_nonneg a.deleted) hx
  have hcast : ((2*(a.cap-a.lag)-a.deleted:ℕ):ℝ) =
      2*((a.cap:ℝ)-(a.lag:ℝ))-(a.deleted:ℝ) := by
    simp only [Nat.cast_sub hd,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_ofNat]
  rw [layerBits,payoff_append,payoff_replicate,payoff_replicate,hcast]
  change (2*((a.cap:ℝ)-(a.lag:ℝ))-(a.deleted:ℝ))*x+(a.lag:ℝ)*y ≤ (a.cap:ℝ)*g
  linarith only [hm1,hm2,hdel]

theorem path_payoff_max (f : ℝ × ℝ → ℝ) (l : List Layer)
    (h : ∀ a ∈ l, LayerOK a)
    (hf : ∀ b : ℝ × ℝ, 0 ≤ b.1 → b.1 ≤ 1 → 0 ≤ f b) :
    payoff f (pathBits l) ≤ maxTotal f l := by
  induction l with
  | nil => simp [pathBits,payoff,maxTotal]
  | cons a l ih =>
    have hh := layer_payoff_max f a (h a (by simp)) hf
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [pathBits,payoff_append,maxTotal,List.map_cons,List.sum_cons]
    change payoff f (pathBits l) ≤ (l.map (fun a => (a.cap:ℝ)*groupMax f a)).sum at ht
    exact add_le_add hh ht

/-- Both the deterministic angular reserve and the maximum Taylor
payment are independent of the realized path and root deletion count. -/
theorem maxTotal_independent (f : ℝ × ℝ → ℝ) (m d q q' : ℕ) (z : ℝ)
    (lag lag' : ℕ → ℕ) :
    maxTotal f (dyadicLayers m d q z lag) =
      maxTotal f (dyadicLayers m d q' z lag') := by
  simp [maxTotal,dyadicLayers,List.map_map,Function.comp_def,groupMax]

theorem groupTotal_independent (theta B : ℝ) (m d q q' : ℕ) (z : ℝ)
    (lag lag' : ℕ → ℕ) :
    groupTotal theta B (dyadicLayers m d q z lag) =
      groupTotal theta B (dyadicLayers m d q' z lag') := by
  simp [groupTotal,dyadicLayers,List.map_map,Function.comp_def,groupPay]

def imagPay (theta : ℝ) (a : ℝ × ℝ) : ℝ :=
  (bernoulli a.1 (a.2*theta)).imagCost

def realPay (theta : ℝ) (a : ℝ × ℝ) : ℝ :=
  (bernoulli a.1 (a.2*theta)).realCost

def cubicBudget (m d : ℕ) (z theta : ℝ) : ℝ :=
  maxTotal (imagPay theta) (dyadicLayers m d 0 z (fun _ => 0))

def fourthBudget (m d : ℕ) (z theta : ℝ) : ℝ :=
  maxTotal (realPay theta) (dyadicLayers m d 0 z (fun _ => 0))

def commonReserve (m d q : ℕ) (z theta B : ℝ) : ℝ :=
  Real.exp (-groupTotal theta B (dyadicLayers m d 0 z (fun _ => 0))+
    ((q:ℝ)+2)*B)

/-- These are concrete finite sums over reference floor capacities and
logistic bits, not assumed bounds on the Taylor costs. -/
theorem literal_costs (m d q : ℕ) (z theta : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ i ≤ d, lag i ≤ m/2^i)
    (hq : q ≤ 2*(m-lag 0)) :
    let fs := (pathBits (dyadicLayers m d q z lag)).map
      (fun a => bernoulli a.1 (a.2*theta))
    sumI fs ≤ cubicBudget m d z theta ∧
      sumE fs ≤ fourthBudget m d z theta := by
  dsimp only
  have hok := dyadic_layers_ok m d q z lag hz hz1 hl hq
  have hi := path_payoff_max (imagPay theta) _ hok
    (fun a ha ha1 => imagCost_nonneg (valid_bernoulli a.1 (a.2*theta) ha ha1))
  have he := path_payoff_max (realPay theta) _ hok
    (fun a ha ha1 => realCost_nonneg (valid_bernoulli a.1 (a.2*theta) ha ha1))
  rw [maxTotal_independent (imagPay theta) m d q 0 z lag (fun _ => 0)] at hi
  rw [maxTotal_independent (realPay theta) m d q 0 z lag (fun _ => 0)] at he
  change (List.map (fun x => (bernoulli x.1 (x.2*theta)).imagCost)
      (pathBits (dyadicLayers m d q z lag))).sum ≤ cubicBudget m d z theta at hi
  change (List.map (fun x => (bernoulli x.1 (x.2*theta)).realCost)
      (pathBits (dyadicLayers m d q z lag))).sum ≤ fourthBudget m d z theta at he
  exact ⟨by simpa [sumI,payoff,cubicBudget,List.map_map,Function.comp_def] using hi,
    by simpa [sumE,payoff,fourthBudget,List.map_map,Function.comp_def] using he⟩

/-- Instantiate the retained-two shifted Gaussian comparison on every
literal path, including root deletions, with all three deterministic
inputs supplied by explicit reference sums. Only the actual phase is
left for the joint expectation. -/
theorem literal_shifted_error (m d q : ℕ) (z theta B phase : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ i ≤ d, lag i ≤ m/2^i)
    (hq : q ≤ 2*(m-lag 0)) (hB : 0 ≤ B) :
    let fs := (pathBits (dyadicLayers m d q z lag)).map
      (fun a => bernoulli a.1 (a.2*theta))
    |Real.cos phase*((fs.map toComplex).prod).re -
      Real.sin phase*((fs.map toComplex).prod).im -
      Real.cos phase*(fs.map Factor.gauss).prod| ≤
      commonReserve m d q z theta B *
        (fourthBudget m d z theta+(cubicBudget m d z theta)^2/2+
          |phase| * cubicBudget m d z theta) := by
  dsimp only
  let fs := (pathBits (dyadicLayers m d q z lag)).map
    (fun a => bernoulli a.1 (a.2*theta))
  let D := commonReserve m d q z theta B
  let T := cubicBudget m d z theta
  let U := fourthBudget m d z theta
  have hp := path_probs _ (dyadic_layers_ok m d q z lag hz hz1 hl hq)
  have hf : ∀ a ∈ fs, Valid a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact valid_bernoulli b.1 (b.2*theta) (hp b hb).1 (hp b hb).2
  obtain ⟨si,se,sp⟩ := raw_nonneg fs hf
  obtain ⟨hi,he⟩ := literal_costs m d q z theta lag hz hz1 hl hq
  change sumI fs ≤ T at hi
  change sumE fs ≤ U at he
  have hT : 0 ≤ T := si.trans hi
  have hsq : (sumI fs)^2 ≤ T^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (add_nonneg hT si)]
  have hpair : pairI fs ≤ T^2/2 :=
    (pairI_le_square fs).trans (by linarith only [hsq])
  have hphase := mul_le_mul_of_nonneg_left hi (abs_nonneg phase)
  have hh := dyadic_allpath_shifted_error m d q z lag hz hz1 hl hq theta B phase hB
  dsimp only at hh
  rw [groupTotal_independent theta B m d q 0 z lag (fun _ => 0)] at hh
  change |Real.cos phase*((fs.map toComplex).prod).re -
      Real.sin phase*((fs.map toComplex).prod).im -
      Real.cos phase*(fs.map Factor.gauss).prod| ≤
      D*(sumE fs+pairI fs+|phase| * sumI fs) at hh
  change _ ≤ D*(U+T^2/2+|phase| * T)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (by linarith only [he,hpair,hphase]) (Real.exp_nonneg _))

#print axioms literal_costs
#print axioms literal_shifted_error

end
end Swarm.BBFM7.RetainedFourier.SourceTaylor
