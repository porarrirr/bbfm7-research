import Swarm.Contributions.BBFM7RetainedBernoulli

/-! Literal good-path retained variance, including root deletions and
arbitrary two further factor omissions. Connects the actual Bernoulli
list to the verified two-omission product telescope. -/

namespace Swarm.BBFM7.RetainedFourier.GoodPath

open Swarm.BBFM7.RetainedFourier
noncomputable section

def lowWeight (L : ℝ) (a : ℝ × ℝ) : ℝ :=
  if |a.2| ≤ 8*L then variance a.1*a.2^2 else 0

def lowVariance (L : ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  (l.map (lowWeight L)).sum

lemma variance_nonneg' (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ variance p := by
  unfold variance
  exact mul_nonneg hp (sub_nonneg.mpr h1)

lemma variance_quarter' (p : ℝ) : variance p ≤ 1/4 := by
  unfold variance
  nlinarith only [sq_nonneg (p-1/2)]

lemma variance_le_prob (p : ℝ) : variance p ≤ p := by
  unfold variance
  nlinarith only [sq_nonneg p]

lemma lowWeight_nonneg (L : ℝ) (a : ℝ × ℝ)
    (hp : 0 ≤ a.1) (h1 : a.1 ≤ 1) : 0 ≤ lowWeight L a := by
  unfold lowWeight
  split_ifs
  · exact mul_nonneg (variance_nonneg' _ hp h1) (sq_nonneg _)
  · norm_num

lemma lowWeight_upper (L : ℝ) (hL : 1 ≤ L) (a : ℝ × ℝ) :
    lowWeight L a ≤ 16*L^2 := by
  unfold lowWeight
  split_ifs with hw
  · have h := mul_nonneg (sub_nonneg.mpr hw)
      (show 0 ≤ 8*L+|a.2| by linarith [abs_nonneg a.2])
    have hv := mul_le_mul_of_nonneg_right (variance_quarter' a.1) (sq_nonneg a.2)
    nlinarith only [h,hv,sq_abs a.2]
  · positivity

lemma cosine_low (t : ℝ) (ht : |t| ≤ 1) :
    (9/20)*t^2 ≤ 1-Real.cos t := by
  have h := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 1+|t| by linarith [abs_nonneg t])
  have ht2 : t^2 ≤ 1 := by nlinarith only [h,sq_abs t]
  have ht4 : t^4 ≤ t^2 := by
    nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)]
  nlinarith only [cos_fourth_upper t,ht4,sq_nonneg t]

/-- Low strides pay their actual variance, while every high stride has
damping at most one. No assumption on the number of large strides. -/
theorem factor_low_damping (L theta : ℝ) (hL : 1 ≤ L)
    (ht : |theta| ≤ 1/(8*L)) (a : ℝ × ℝ)
    (hp : 0 ≤ a.1) (h1 : a.1 ≤ 1) :
    (bernoulli a.1 (a.2*theta)).damp ≤
      Real.exp (-(9/20)*theta^2*lowWeight L a) := by
  have hv := variance_nonneg' _ hp h1
  change Real.exp (-(variance a.1*(1-Real.cos (a.2*theta)))) ≤ _
  apply Real.exp_le_exp.mpr
  unfold lowWeight
  split_ifs with hw
  · have hLpos : 0 < 8*L := by linarith
    have htheta := (le_div_iff₀ hLpos).mp ht
    have hprod := mul_le_mul_of_nonneg_right hw (abs_nonneg theta)
    have hsmall : |a.2*theta| ≤ 1 := by
      rw [abs_mul]
      nlinarith only [htheta,hprod]
    have hh := mul_le_mul_of_nonneg_left (cosine_low (a.2*theta) hsmall) hv
    nlinarith only [hh]
  · have hh := mul_nonneg hv (sub_nonneg.mpr (Real.cos_le_one (a.2*theta)))
    nlinarith only [hh]

/-- Bound the exact maximum over all products with at most k omissions.
The proof follows the max recursion of retained, not a heuristic
multiplicative correction after deleting small damping factors. -/
theorem retained_weight_payment (l : List (ℝ × ℝ)) (theta c B : ℝ)
    (hc : 0 ≤ c) (hB : 0 ≤ B) (v : ℝ × ℝ → ℝ)
    (hp : ∀ a ∈ l, 0 ≤ a.1 ∧ a.1 ≤ 1)
    (h : ∀ a ∈ l, v a ≤ B ∧
      (bernoulli a.1 (a.2*theta)).damp ≤ Real.exp (-c*v a))
    (k : ℕ) :
    retained k (l.map (fun a => bernoulli a.1 (a.2*theta))) ≤
      Real.exp (-c*((l.map v).sum-(k:ℝ)*B)) := by
  induction l generalizing k with
  | nil =>
    change (1:ℝ) ≤ Real.exp (-c*(0-(k:ℝ)*B))
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hc (mul_nonneg (Nat.cast_nonneg k) hB)]
  | cons a l ih =>
    have ht : ∀ b ∈ l, 0 ≤ b.1 ∧ b.1 ≤ 1 := fun b hb =>
      hp b (by simp [hb])
    have hb : ∀ b ∈ l, v b ≤ B ∧
        (bernoulli b.1 (b.2*theta)).damp ≤ Real.exp (-c*v b) := fun b hb =>
      h b (by simp [hb])
    have ha := h a (by simp)
    let fs := l.map (fun a => bernoulli a.1 (a.2*theta))
    have hvalid : ∀ f ∈ fs, Valid f := by
      intro f hf
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hf
      exact valid_bernoulli b.1 (b.2*theta) (ht b hb').1 (ht b hb').2
    have hstep (j : ℕ) :
        (bernoulli a.1 (a.2*theta)).damp*retained j fs ≤
          Real.exp (-c*(v a+(l.map v).sum-(j:ℝ)*B)) := by
      calc
        _ ≤ Real.exp (-c*v a)*Real.exp (-c*((l.map v).sum-(j:ℝ)*B)) :=
          mul_le_mul ha.2 (ih ht hb j) (retained_nonneg fs hvalid j)
            (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring
    cases k with
    | zero =>
      simpa [retained,fs] using hstep 0
    | succ k =>
      change max (retained k fs) ((bernoulli a.1 (a.2*theta)).damp*retained (k+1) fs) ≤
        Real.exp (-c*(v a+(l.map v).sum-((k+1:ℕ):ℝ)*B))
      apply max_le_iff.mpr
      constructor
      · calc
          _ ≤ Real.exp (-c*((l.map v).sum-(k:ℝ)*B)) := ih ht hb k
          _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            push_cast
            have hh := mul_le_mul_of_nonneg_left ha.1 hc
            nlinarith only [hh]
      · exact hstep (k+1)

theorem retained_low_variance (l : List (ℝ × ℝ)) (L theta : ℝ)
    (hL : 1 ≤ L) (ht : |theta| ≤ 1/(8*L))
    (hp : ∀ a ∈ l, 0 ≤ a.1 ∧ a.1 ≤ 1) (k : ℕ) :
    retained k (l.map (fun a => bernoulli a.1 (a.2*theta))) ≤
      Real.exp (-(9/20)*theta^2*(lowVariance L l-(k:ℝ)*16*L^2)) := by
  have hh := retained_weight_payment l theta ((9/20)*theta^2) (16*L^2)
    (by positivity) (by positivity) (lowWeight L) hp
    (fun a ha => ⟨lowWeight_upper L hL a,
      by simpa only [neg_mul] using factor_low_damping L theta hL ht a (hp a ha).1 (hp a ha).2⟩) k
  calc
    _ ≤ Real.exp (-((9/20)*theta^2)*((l.map (lowWeight L)).sum-(k:ℝ)*(16*L^2))) := hh
    _ = _ := by unfold lowVariance; congr 1 <;> ring

/-! The following list describes literal bit counts, not merely a
postulated variance bound on an arbitrary list. A level has 2(m-lag)
original stride-w bits and lag merged stride-2w bits. Root deletions
remove q original unit bits, before the two telescope omissions. -/
structure Layer where
  cap : ℕ
  lag : ℕ
  deleted : ℕ
  tilt : ℝ
  stride : ℝ

def LayerOK (a : Layer) : Prop :=
  a.lag ≤ a.cap ∧ a.deleted ≤ 2*(a.cap-a.lag) ∧
    0 ≤ a.tilt ∧ a.tilt ≤ 1 ∧ 0 ≤ a.stride ∧
    (a.deleted ≠ 0 → a.stride = 1)

def probability (z : ℝ) : ℝ := z/(1+z)

lemma probability_bounds (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ probability z ∧ probability z ≤ 1 := by
  unfold probability
  refine ⟨div_nonneg hz (by linarith), ?_⟩
  exact (div_le_iff₀ (show 0 < 1+z by linarith)).2 (by linarith)

def layerBits (a : Layer) : List (ℝ × ℝ) :=
  List.replicate (2*(a.cap-a.lag)-a.deleted) (probability a.tilt,a.stride) ++
    List.replicate a.lag (probability (a.tilt^2),2*a.stride)

def pathBits : List Layer → List (ℝ × ℝ)
  | [] => []
  | a::as => layerBits a ++ pathBits as

def layerRef (L : ℝ) (a : Layer) : ℝ :=
  2*(a.cap:ℝ)*lowWeight L (probability a.tilt,a.stride)

def layerLoss (L : ℝ) (a : Layer) : ℝ :=
  if |a.stride| ≤ 8*L then 2*(a.lag:ℝ)*probability a.tilt*a.stride^2 else 0

def referenceLow (L : ℝ) (l : List Layer) : ℝ := (l.map (layerRef L)).sum
def lossTotal (L : ℝ) (l : List Layer) : ℝ := (l.map (layerLoss L)).sum
def deletedTotal (l : List Layer) : ℝ := (l.map (fun a => (a.deleted:ℝ))).sum

lemma lowVariance_cons (L : ℝ) (a : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    lowVariance L (a::l) = lowWeight L a+lowVariance L l := rfl

lemma lowVariance_append (L : ℝ) (l r : List (ℝ × ℝ)) :
    lowVariance L (l++r) = lowVariance L l+lowVariance L r := by
  simp [lowVariance,List.map_append,List.sum_append]

lemma lowVariance_replicate (L : ℝ) (n : ℕ) (a : ℝ × ℝ) :
    lowVariance L (List.replicate n a) = (n:ℝ)*lowWeight L a := by
  induction n with
  | zero => simp [lowVariance]
  | succ n ih =>
    rw [List.replicate_succ,lowVariance_cons,ih,Nat.cast_succ]
    ring

lemma eq_of_replicate_mem {α : Type*} (n : ℕ) (x y : α)
    (h : y ∈ List.replicate n x) : y = x := by
  exact (List.mem_replicate.mp h).2

lemma layer_probs (a : Layer) (ha : LayerOK a) :
    ∀ b ∈ layerBits a, 0 ≤ b.1 ∧ b.1 ≤ 1 := by
  intro b hb
  unfold layerBits at hb
  rcases List.mem_append.mp hb with h | h
  · obtain rfl := eq_of_replicate_mem _ _ _ h
    exact probability_bounds a.tilt ha.2.2.1
  · obtain rfl := eq_of_replicate_mem _ _ _ h
    exact probability_bounds (a.tilt^2) (sq_nonneg _)

lemma path_probs (l : List Layer) (h : ∀ a ∈ l, LayerOK a) :
    ∀ b ∈ pathBits l, 0 ≤ b.1 ∧ b.1 ≤ 1 := by
  induction l with
  | nil => simp [pathBits]
  | cons a l ih =>
    intro b hb
    rw [pathBits,List.mem_append] at hb
    exact hb.elim (layer_probs a (h a (by simp)) b)
      (ih (fun a ha => h a (by simp [ha])) b)

/-- A pointwise payment for exactly the literal merged and deleted
bits. The merged bits can only improve the retained low variance. -/
theorem layer_reserve (L : ℝ) (a : Layer) (ha : LayerOK a) :
    layerRef L a-layerLoss L a-(a.deleted:ℝ)/4 ≤ lowVariance L (layerBits a) := by
  rcases ha with ⟨hl,hd,hz,hz1,hw,hunit⟩
  have hp := probability_bounds a.tilt hz
  have hpd := probability_bounds (a.tilt^2) (sq_nonneg _)
  have hdouble := mul_nonneg (Nat.cast_nonneg a.lag)
    (lowWeight_nonneg L (probability (a.tilt^2),2*a.stride) hpd.1 hpd.2)
  have hmerge : 2*(a.lag:ℝ)*lowWeight L (probability a.tilt,a.stride) ≤ layerLoss L a := by
    unfold lowWeight layerLoss
    simp only [Prod.fst,Prod.snd]
    split_ifs with h
    · have hh := mul_le_mul_of_nonneg_left (variance_le_prob (probability a.tilt))
        (show 0 ≤ 2*(a.lag:ℝ)*a.stride^2 by positivity)
      nlinarith only [hh]
    · simp
  have hdel : (a.deleted:ℝ)*lowWeight L (probability a.tilt,a.stride) ≤ (a.deleted:ℝ)/4 := by
    by_cases hq : a.deleted = 0
    · simp [hq]
    · have hlow : lowWeight L (probability a.tilt,a.stride) ≤ 1/4 := by
        unfold lowWeight
        simp only [Prod.fst,Prod.snd]
        rw [hunit hq]
        split_ifs
        · simpa using variance_quarter' (probability a.tilt)
        · norm_num
      have hh := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg a.deleted)
      linarith only [hh]
  have hcast : ((2*(a.cap-a.lag)-a.deleted:ℕ):ℝ) =
      2*((a.cap:ℝ)-(a.lag:ℝ))-(a.deleted:ℝ) := by
    simp only [Nat.cast_sub hd,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_ofNat]
  rw [layerBits,lowVariance_append,lowVariance_replicate,lowVariance_replicate,hcast]
  unfold layerRef
  nlinarith only [hmerge,hdel,hdouble]

theorem path_reserve (L : ℝ) (l : List Layer) (h : ∀ a ∈ l, LayerOK a) :
    referenceLow L l-lossTotal L l-deletedTotal l/4 ≤ lowVariance L (pathBits l) := by
  induction l with
  | nil => simp [referenceLow,lossTotal,deletedTotal,pathBits,lowVariance]
  | cons a l ih =>
    have hhead := layer_reserve L a (h a (by simp))
    have htail := ih (fun b hb => h b (by simp [hb]))
    simp only [referenceLow,lossTotal,deletedTotal,List.map_cons,List.sum_cons,
      pathBits,lowVariance_append] at *
    linarith only [hhead,htail]

/-- Literal dyadic source levels (d+1 layers, including the root).
Only root original unit bits are deleted. -/
def dyadicLayers (m d q : ℕ) (z : ℝ) (lag : ℕ → ℕ) : List Layer :=
  (List.range (d+1)).map (fun i =>
    ⟨m/2^i,lag i,if i=0 then q else 0,z^(2^i:ℕ),(2:ℝ)^i⟩)

lemma dyadic_layers_ok (m d q : ℕ) (z : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ i ≤ d, lag i ≤ m/2^i)
    (hq : q ≤ 2*(m-lag 0)) :
    ∀ a ∈ dyadicLayers m d q z lag, LayerOK a := by
  have hpow (n : ℕ) : z^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hz).trans (by simpa using hz1)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hi' : i ≤ d := by have hh := List.mem_range.mp hi; omega
  unfold LayerOK
  dsimp only
  refine ⟨hl i hi',?_,pow_nonneg hz _,hpow _,by positivity,?_⟩
  · by_cases h : i = 0
    · subst i
      simpa using hq
    · simp [h]
  · intro h
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp [hi0] at h

lemma root_sum (q d : ℕ) :
    ((List.range (d+1)).map (fun i => if i=0 then (q:ℝ) else 0)).sum = (q:ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp [ih]

lemma dyadic_deleted (m d q : ℕ) (z : ℝ) (lag : ℕ → ℕ) :
    deletedTotal (dyadicLayers m d q z lag) = (q:ℝ) := by
  unfold deletedTotal dyadicLayers
  rw [List.map_map]
  change ((List.range (d+1)).map (fun i =>
    ((if i=0 then q else 0:ℕ):ℝ))).sum = _
  have he : (fun i : ℕ => ((if i=0 then q else 0:ℕ):ℝ)) =
      (fun i : ℕ => if i=0 then (q:ℝ) else 0) := by
    funext i
    split_ifs <;> simp
  rw [he]
  exact root_sum q d

/-- On the good event, the exact two-omission retained damping of
the actual path factor list is at most exp(-3 V theta^2/8).
The only remaining numeric inputs are the reference bounds and the
definition of the good event, not a damping premise. -/
theorem dyadic_good_path_damping (m d q : ℕ) (z : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ i ≤ d, lag i ≤ m/2^i)
    (hq : q ≤ 2*(m-lag 0)) (hq2 : q ≤ 2)
    (L N V theta : ℝ) (hL : 1 ≤ L) (hN : 65536 ≤ N)
    (hV : N*L^2/2 ≤ V) (ht : |theta| ≤ 1/(8*L))
    (hV0 : 49/50*V ≤ referenceLow L (dyadicLayers m d q z lag))
    (hgood : lossTotal L (dyadicLayers m d q z lag) ≤ V/8) :
    retained 2 ((pathBits (dyadicLayers m d q z lag)).map
      (fun a => bernoulli a.1 (a.2*theta))) ≤ Real.exp (-(3/8)*V*theta^2) := by
  let layers := dyadicLayers m d q z lag
  have hok := dyadic_layers_ok m d q z lag hz hz1 hl hq
  have hp := path_probs layers hok
  have hres := path_reserve L layers hok
  change referenceLow L layers-lossTotal L layers-deletedTotal layers/4 ≤
    lowVariance L (pathBits layers) at hres
  have he : deletedTotal layers = (q:ℝ) := dyadic_deleted m d q z lag
  rw [he] at hres
  have hq' : (q:ℝ) ≤ 2 := by exact_mod_cast hq2
  have hbig : 32768*L^2 ≤ V := by
    have hh := mul_le_mul_of_nonneg_right hN (sq_nonneg L)
    linarith only [hh,hV]
  have hL2 : 1 ≤ L^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L+1 by linarith)]
  change 49/50*V ≤ referenceLow L layers at hV0
  change lossTotal L layers ≤ V/8 at hgood
  have hvar : (5/6)*V ≤ lowVariance L (pathBits layers)-32*L^2 := by
    linarith only [hres,hq',hbig,hL2,hV0,hgood]
  have hh := retained_low_variance (pathBits layers) L theta hL ht hp 2
  apply hh.trans
  apply Real.exp_le_exp.mpr
  norm_num
  have hh' := mul_le_mul_of_nonneg_left hvar (show 0 ≤ (9/20)*theta^2 by positivity)
  nlinarith only [hh']

/-- Direct use in the existing two-omission Fourier estimate. -/
theorem dyadic_good_path_centered_error (m d q : ℕ) (z : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ i ≤ d, lag i ≤ m/2^i)
    (hq : q ≤ 2*(m-lag 0)) (hq2 : q ≤ 2)
    (L N V theta phase : ℝ) (hL : 1 ≤ L) (hN : 65536 ≤ N)
    (hV : N*L^2/2 ≤ V) (ht : |theta| ≤ 1/(8*L))
    (hV0 : 49/50*V ≤ referenceLow L (dyadicLayers m d q z lag))
    (hgood : lossTotal L (dyadicLayers m d q z lag) ≤ V/8) :
    let fs := (pathBits (dyadicLayers m d q z lag)).map
      (fun a => bernoulli a.1 (a.2*theta))
    |Real.cos phase*((fs.map toComplex).prod).re -
      Real.sin phase*((fs.map toComplex).prod).im -
      (fs.map Factor.gauss).prod| ≤
      Real.exp (-(3/8)*V*theta^2)*(sumE fs+(|phase|+sumI fs)^2/2) := by
  exact bernoulli_centered_error _ theta phase _
    (path_probs _ (dyadic_layers_ok m d q z lag hz hz1 hl hq))
    (dyadic_good_path_damping m d q z lag hz hz1 hl hq hq2 L N V theta hL hN hV ht hV0 hgood)

#print axioms dyadic_good_path_damping
#print axioms dyadic_good_path_centered_error

end
end Swarm.BBFM7.RetainedFourier.GoodPath
