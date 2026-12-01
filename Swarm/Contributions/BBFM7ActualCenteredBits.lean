import Swarm.Contributions.BBFM7JointCurvatureIntegral
import Swarm.Contributions.BBFM7GoodPathDamping

/-! Identify the actual normalized complex path with exactly the list of
centered Bernoulli factors used by the retained-two telescope. Only
original numerator paths (q=0) are used. -/
open Polynomial Finset BinaryResearch

namespace Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
open JointMoments JointMoments.AggregateLoss
open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath
noncomputable section

def cis (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_re (x : ℝ) : (cis x).re = Real.cos x := by
  simp only [cis, Complex.exp_ofReal_mul_I_re]

lemma cis_im (x : ℝ) : (cis x).im = Real.sin x := by
  simp only [cis, Complex.exp_ofReal_mul_I_im]

def raw (p x : ℝ) : ℂ := (1-(p:ℂ))+(p:ℂ)*cis x

lemma raw_probability (z x : ℝ) (hz : 0 ≤ z) :
    raw (probability z) x = centeredPoint z x / (1+(z:ℂ)) +
      1 / (1+(z:ℂ)) := by
  have hne : (1+(z:ℂ)) ≠ 0 := by
    exact_mod_cast (show (1+z:ℝ) ≠ 0 by linarith)
  unfold raw probability centeredPoint cis
  push_cast
  field_simp [hne]
  <;> ring

lemma raw_probability' (z x : ℝ) (hz : 0 ≤ z) :
    raw (probability z) x = (1+centeredPoint z x)/(1+(z:ℂ)) := by
  rw [raw_probability z x hz, add_div]
  ring

lemma point_square (z x : ℝ) :
    centeredPoint z x ^ 2 = centeredPoint (z^2) (2*x) := by
  change ((z:ℂ)*cis x)^2 = ((z^2:ℝ):ℂ)*cis (2*x)
  rw [mul_pow, pow_two (cis x), ← cis_add, Complex.ofReal_pow]
  rw [show x+x=2*x by ring]

/-- Single-bit phase centering is an exact identity, for every p and x. -/
lemma raw_centered (p x : ℝ) :
    raw p x = cis (p*x)*toComplex (bernoulli p x) := by
  have he : toComplex (bernoulli p x) =
      ((1-p:ℝ):ℂ)*cis (-p*x)+(p:ℂ)*cis ((1-p)*x) := by
    apply Complex.ext
    · simp [toComplex, bernoulli, bernRe, Complex.add_re,
        Complex.mul_re, cis_re]
    · simp [toComplex, bernoulli, bernIm, Complex.add_im,
        Complex.mul_im, cis_im]
  symm
  rw [he, mul_add]
  calc
    _ = ((1-p:ℝ):ℂ)*(cis (p*x)*cis (-p*x))+
        (p:ℂ)*(cis (p*x)*cis ((1-p)*x)) := by ring
    _ = raw p x := by
      rw [← cis_add, ← cis_add, show p*x + -p*x = 0 by ring,
        show p*x+(1-p)*x=x by ring, cis_zero]
      simp [raw]

def rawProd (l : List (ℝ × ℝ)) (theta : ℝ) : ℂ :=
  (l.map (fun a => raw a.1 (a.2*theta))).prod

def bitsMean (l : List (ℝ × ℝ)) : ℝ :=
  (l.map (fun a => a.1*a.2)).sum

def bitsVariance (l : List (ℝ × ℝ)) : ℝ :=
  (l.map (fun a => variance a.1*a.2^2)).sum

def factors (l : List (ℝ × ℝ)) (theta : ℝ) : List Factor :=
  l.map (fun a => bernoulli a.1 (a.2*theta))

theorem rawProd_centered (l : List (ℝ × ℝ)) (theta : ℝ) :
    rawProd l theta =
      cis (bitsMean l*theta)*((factors l theta).map toComplex).prod := by
  induction l with
  | nil => simp [rawProd, bitsMean, factors, cis_zero]
  | cons a l ih =>
    simp only [rawProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [raw_centered a.1 (a.2*theta), ih]
    simp only [factors, List.map_cons, List.prod_cons, bitsMean, List.sum_cons]
    rw [show (a.1*a.2+(l.map (fun b => b.1*b.2)).sum)*theta =
      a.1*(a.2*theta)+(l.map (fun b => b.1*b.2)).sum*theta by ring,
      cis_add]
    ring

theorem gaussian_product (l : List (ℝ × ℝ)) (theta : ℝ) :
    ((factors l theta).map Factor.gauss).prod =
      Real.exp (-(bitsVariance l*theta^2/2)) := by
  induction l with
  | nil => simp [factors, bitsVariance]
  | cons a l ih =>
    simp only [factors, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    change Real.exp (-(variance a.1*(a.2*theta)^2/2)) *
      Real.exp (-(bitsVariance l*theta^2/2)) = _
    rw [← Real.exp_add]
    congr 1
    simp only [bitsVariance, List.map_cons, List.sum_cons]
    ring

def layers : ℕ → ℕ → ℝ → ℝ → (ℕ → ℕ) → List Layer
  | 0, _, _, _, _ => []
  | d+1, m, z, w, lag =>
    ⟨m,lag 0,0,z,w⟩ ::
      layers d (m/2) (z^2) (2*w) (fun i => lag (i+1))

lemma range_shift (d : ℕ) :
    List.range (d+1) = 0 :: (List.range d).map Nat.succ := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [List.range_succ (d+1), ih, List.range_succ d]
    simp

/-- Exact list order and all capacities, tilts and strides agree with
the pre-existing retained damping definition. -/
theorem layers_eq_range (d m : ℕ) (z w : ℝ) (lag : ℕ → ℕ) :
    layers d m z w lag =
      (List.range d).map (fun i =>
        (⟨m/2^i,lag i,0,z^(2^i:ℕ),w*(2:ℝ)^i⟩ : Layer)) := by
  induction d generalizing m z w lag with
  | zero => rfl
  | succ d ih =>
    rw [layers, ih, range_shift]
    simp only [List.map_cons, List.map_map, Function.comp_apply,
      pow_zero, Nat.div_one, pow_one, mul_one]
    have he : (fun i : ℕ =>
        (⟨m/2/2^i,lag (i+1),0,(z^2)^(2^i:ℕ),(2*w)*(2:ℝ)^i⟩ : Layer)) =
      (fun i : ℕ =>
        (⟨m/2^(i+1),lag (i+1),0,z^(2^(i+1):ℕ),w*(2:ℝ)^(i+1)⟩ : Layer)) := by
      funext i
      have hn : (2:ℕ)^(i+1) = 2*2^i := by rw [pow_succ]; ring
      have hdiv : m/2/2^i = m/2^(i+1) := by
        rw [Nat.div_div_eq_div_mul, hn]
      have hz : (z^2)^(2^i:ℕ) = z^(2^(i+1):ℕ) := by rw [hn, pow_mul]
      have hw : (2*w)*(2:ℝ)^i = w*(2:ℝ)^(i+1) := by rw [pow_succ]; ring
      rw [hdiv,hz,hw]
    simpa only [he, Nat.succ_eq_add_one]

theorem layers_dyadic (d m : ℕ) (z : ℝ) (lag : ℕ → ℕ) :
    layers (d+1) m z 1 lag = dyadicLayers m d 0 z lag := by
  rw [layers_eq_range, dyadicLayers]
  simp

def CapOK (d m : ℕ) (lag : ℕ → ℕ) : Prop :=
  ∀ i < d, lag i ≤ m/2^i

lemma cap_tail (d m : ℕ) (lag : ℕ → ℕ)
    (h : CapOK (d+1) m lag) :
    CapOK d (m/2) (fun i => lag (i+1)) := by
  intro i hi
  have hh := h (i+1) (by omega)
  rw [Nat.div_div_eq_div_mul]
  simpa only [pow_succ, mul_comm (2^i:ℕ) 2] using hh

lemma cap_cons (d m l : ℕ) (tail : ℕ → ℕ) (hl : l ≤ m)
    (ht : CapOK d (m/2) tail) : CapOK (d+1) m (consLag l tail) := by
  intro i hi
  cases i with
  | zero => simpa [consLag] using hl
  | succ i =>
    have hh := ht i (by omega)
    rw [Nat.div_div_eq_div_mul] at hh
    simpa only [consLag, pow_succ, mul_comm (2^i:ℕ) 2] using hh

/-- Every supported path satisfies the capacity bounds. This makes
pointwise retained estimates applicable to the existing jointExpect,
which is formally a functional on all functions ℕ → ℕ. -/
theorem joint_mono_cap (d m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 ≤ z) (f g : (ℕ → ℕ) → ℝ)
    (h : ∀ lag, CapOK d m lag → f lag ≤ g lag) :
    jointExpect d m a b z f ≤ jointExpect d m a b z g := by
  induction d generalizing m a b z f g with
  | zero =>
    exact h _ (by intro i hi; omega)
  | succ d ih =>
    simp only [jointExpect]
    apply conditional_mono m a b ha z hz
    intro l hl
    apply ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)
    intro tail ht
    exact h (consLag l tail) (cap_cons d m l tail hl ht)

/-- One dyadic layer has precisely its original and merged bits. -/
theorem rawProd_layer (m l : ℕ) (z w theta : ℝ)
    (hz : 0 ≤ z) (hl : l ≤ m) :
    rawProd (layerBits ⟨m,l,0,z,w⟩) theta =
      localRatio z (centeredPoint z (w*theta)) m (m-l) := by
  simp only [rawProd, layerBits, Nat.sub_zero, List.map_append,
    List.prod_append, List.map_replicate, List.prod_replicate]
  rw [localRatio_bit_product, show m-(m-l)=l by omega,
    raw_probability' z (w*theta) hz, raw_probability' (z^2) (2*w*theta) (sq_nonneg z),
    point_square, Complex.ofReal_pow, show 2*w*theta=2*(w*theta) by ring]

/-- The actual normalized path product is the uncentered product of
the literal list, at every supported path, without any independence
assumption on different lag choices. -/
theorem rawProd_path (d m : ℕ) (z w theta : ℝ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (h : CapOK d m lag) :
    rawProd (pathBits (layers d m z w lag)) theta =
      charProduct d m z (centeredPoint z (w*theta)) lag := by
  induction d generalizing m z w lag with
  | zero => simp [layers, pathBits, rawProd, charProduct]
  | succ d ih =>
    rw [layers, pathBits]
    have he : rawProd (layerBits ⟨m,lag 0,0,z,w⟩ ++
        pathBits (layers d (m/2) (z^2) (2*w) (fun i => lag (i+1)))) theta =
      rawProd (layerBits ⟨m,lag 0,0,z,w⟩) theta *
        rawProd (pathBits (layers d (m/2) (z^2) (2*w) (fun i => lag (i+1)))) theta := by
      simp [rawProd]
    rw [he, rawProd_layer m (lag 0) z w theta hz
      (by simpa using h 0 (by omega)),
      ih (m/2) (z^2) (2*w) (fun i => lag (i+1)) (sq_nonneg z) (cap_tail d m lag h),
      charProduct, point_square, show 2*w*theta=2*(w*theta) by ring]

def actualBits (d m : ℕ) (z : ℝ) (lag : ℕ → ℕ) : List (ℝ × ℝ) :=
  pathBits (layers d m z 1 lag)

theorem actualBits_dyadic (d m : ℕ) (z : ℝ) (lag : ℕ → ℕ) :
    actualBits (d+1) m z lag = pathBits (dyadicLayers m d 0 z lag) := by
  rw [actualBits, layers_dyadic]

def rotated (l : List (ℝ × ℝ)) (theta k : ℝ) : ℝ :=
  Real.cos ((bitsMean l-k)*theta)*((factors l theta).map toComplex).prod.re -
    Real.sin ((bitsMean l-k)*theta)*((factors l theta).map toComplex).prod.im

def shiftedGaussian (l : List (ℝ × ℝ)) (theta k : ℝ) : ℝ :=
  Real.cos ((bitsMean l-k)*theta)*Real.exp (-(bitsVariance l*theta^2/2))

theorem actual_rotated (d m : ℕ) (z theta : ℝ) (k : ℕ) (lag : ℕ → ℕ)
    (hz : 0 ≤ z) (h : CapOK d m lag) :
    (centerFactor k theta * charProduct d m z (centeredPoint z theta) lag).re =
      rotated (actualBits d m z lag) theta (k:ℝ) := by
  have hp := rawProd_path d m z 1 theta lag hz h
  simp only [one_mul] at hp
  rw [← hp, rawProd_centered]
  have hphase : centerFactor k theta = cis (-(k:ℝ)*theta) := by
    simp [centerFactor, cis]
  rw [hphase, ← mul_assoc, ← cis_add]
  rw [show -(k:ℝ)*theta +
      bitsMean (pathBits (layers d m z 1 lag))*theta =
      (bitsMean (pathBits (layers d m z 1 lag))-(k:ℝ))*theta by ring]
  simp only [rotated, actualBits, Complex.mul_re, cis_re, cis_im]

theorem jointPhase_rotated (d m : ℕ) (z theta : ℝ) (k : ℕ) (hz : 0 ≤ z) :
    jointPhase d m z k theta =
      jointExpect d m m 0 z (fun lag =>
        rotated (actualBits d m z lag) theta (k:ℝ)) := by
  unfold jointPhase
  apply le_antisymm
  · exact joint_mono_cap d m m 0 le_rfl z hz _ _
      (fun lag h => (actual_rotated d m z theta k lag hz h).le)
  · exact joint_mono_cap d m m 0 le_rfl z hz _ _
      (fun lag h => (actual_rotated d m z theta k lag hz h).ge)

/-- Exact source phase equals the expectation of the centered factor
list from #310. Only the deterministic envelope remains to be proved
when applying the retained-two theorem. -/
theorem actual_retained_error (d m : ℕ) (z theta D : ℝ) (k : ℕ)
    (lag : ℕ → ℕ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h : CapOK (d+1) m lag)
    (hD : retained 2 (factors (actualBits (d+1) m z lag) theta) ≤ D) :
    |(centerFactor k theta *
       charProduct (d+1) m z (centeredPoint z theta) lag).re -
      shiftedGaussian (actualBits (d+1) m z lag) theta (k:ℝ)| ≤
      D*(sumE (factors (actualBits (d+1) m z lag) theta) +
        pairI (factors (actualBits (d+1) m z lag) theta) +
        |Real.sin ((bitsMean (actualBits (d+1) m z lag)-(k:ℝ))*theta)| *
          sumI (factors (actualBits (d+1) m z lag) theta)) := by
  let l := actualBits (d+1) m z lag
  let fs := factors l theta
  let phase := (bitsMean l-(k:ℝ))*theta
  have hp : ∀ a ∈ l, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
    dsimp [l]
    rw [actualBits_dyadic]
    apply path_probs
    exact dyadic_layers_ok m d 0 z lag hz hz1
      (fun i hi => h i (by omega)) (Nat.zero_le _)
  have hf : ∀ a ∈ fs, Valid a := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact valid_bernoulli b.1 (b.2*theta) (hp b hb).1 (hp b hb).2
  have hh := bernoulli_product_error l theta phase hp
  change |Real.cos phase*(fs.map toComplex).prod.re -
      Real.sin phase*(fs.map toComplex).prod.im -
      Real.cos phase*(fs.map Factor.gauss).prod| ≤ _ at hh
  have hd : retained 1 fs ≤ D := (retained_mono fs hf 1).trans hD
  obtain ⟨hi,he,hp'⟩ := raw_nonneg fs hf
  rw [actual_rotated (d+1) m z theta k lag hz h]
  change |Real.cos phase*(fs.map toComplex).prod.re -
      Real.sin phase*(fs.map toComplex).prod.im -
      Real.cos phase*Real.exp (-(bitsVariance l*theta^2/2))| ≤ _
  rw [← gaussian_product l theta]
  change _ ≤ D*(sumE fs+pairI fs+|Real.sin phase|*sumI fs)
  calc
    _ ≤ retained 1 fs*sumE fs+retained 2 fs*pairI fs+
        |Real.sin phase|*(retained 1 fs*sumI fs) := hh
    _ ≤ D*sumE fs+D*pairI fs+|Real.sin phase|*(D*sumI fs) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd he)
        (mul_le_mul_of_nonneg_right hD hp'))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hi) (abs_nonneg _))
    _ = _ := by ring

end
end Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
