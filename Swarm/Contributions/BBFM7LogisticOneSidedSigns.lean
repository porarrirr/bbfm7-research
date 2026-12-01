import Swarm.Contributions.BBFM7OneSidedFourier
import Swarm.Contributions.BBFM7GoodPathDamping

/-! Logistic signs on every literal dyadic bit on the low arc. The
one-sided product theorem of #334 is instantiated with the exact bit
multiplicities of #310, not a new model of independent path lags. -/
namespace Swarm.BBFM7.RetainedFourier.LogisticSigns
open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath
open Swarm.BBFM7.RetainedFourier.OneSided
noncomputable section

private theorem im_deriv (p t : ℝ) :
    HasDerivAt (bernIm p)
      (variance p * (Real.cos ((1-p)*t) - Real.cos (p*t))) t := by
  have h0 : HasDerivAt (fun x : ℝ => (-p)*x) (-p) t := by
    simpa using ((hasDerivAt_id t).const_mul (-p))
  have h1 : HasDerivAt (fun x : ℝ => (1-p)*x) (1-p) t := by
    simpa using ((hasDerivAt_id t).const_mul (1-p))
  have h := (h0.sin.const_mul (1-p)).add (h1.sin.const_mul p)
  change HasDerivAt (bernIm p)
    ((1-p)*(Real.cos (-p*t)*(-p))+p*(Real.cos ((1-p)*t)*(1-p))) t at h
  have he : (1-p)*(Real.cos (-p*t)*(-p))+p*(Real.cos ((1-p)*t)*(1-p)) =
      variance p*(Real.cos ((1-p)*t)-Real.cos (p*t)) := by
    rw [show -p*t = -(p*t) by ring, Real.cos_neg]
    unfold variance
    ring
  rw [he] at h
  exact h

/-- No upper bound on t is needed. Only the small *centered* angle
p*t is required. In particular arbitrarily large dyadic strides work. -/
theorem bit_signs (p t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ht : 0 ≤ t) (hsmall : p*t ≤ 1-2*p) :
    0 ≤ bernRe p t ∧ bernIm p t ≤ 0 := by
  have hq : 0 ≤ 1-p := by linarith
  have hy : 0 ≤ p*t := mul_nonneg hp ht
  have hy1 : p*t ≤ 1 := by linarith
  have hy2 : (p*t)^2 ≤ p*t := by
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy1)]
  constructor
  · have h0 := mul_le_mul_of_nonneg_left
      (Real.one_sub_sq_div_two_le_cos (x := p*t)) hq
    have h1 := mul_le_mul_of_nonneg_left
      (Real.neg_one_le_cos ((1-p)*t)) hp
    have h2 : (1-p)*(p*t)^2 ≤ p*t := calc
      _ ≤ (p*t)^2 := by
        simpa using mul_le_mul_of_nonneg_right
          (show 1-p ≤ 1 by linarith) (sq_nonneg (p*t))
      _ ≤ _ := hy2
    rw [bernRe, show -p*t = -(p*t) by ring, Real.cos_neg]
    nlinarith only [h0,h1,h2,hsmall,hy]
  · by_cases h4 : t ≤ 4
    · have hd : Differentiable ℝ (bernIm p) :=
        fun x => (im_deriv p x).differentiableAt
      have ha : AntitoneOn (bernIm p) (Set.Icc (0:ℝ) 4) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          hd.continuous.continuousOn hd.differentiableOn
        intro x hx
        have hx' : x ∈ Set.Icc (0:ℝ) 4 := interior_subset hx
        have hA : 0 ≤ Real.sin (x/2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith [hx'.1]) (by linarith [hx'.2,Real.two_le_pi])
        have hB0 : 0 ≤ (1-2*p)*x/2 :=
          div_nonneg (mul_nonneg (by linarith) hx'.1) (by norm_num)
        have hB1 : (1-2*p)*x/2 ≤ Real.pi := by
          have hh := mul_le_mul_of_nonneg_right
            (show 1-2*p ≤ 1 by linarith) hx'.1
          linarith [hx'.2,Real.two_le_pi]
        have hB := Real.sin_nonneg_of_nonneg_of_le_pi hB0 hB1
        have he : Real.cos ((1-p)*x) - Real.cos (p*x) =
            -2 * Real.sin (x/2) * Real.sin ((1-2*p)*x/2) := by
          rw [show (1-p)*x = x/2 + (1-2*p)*x/2 by ring,
            show p*x = x/2 - (1-2*p)*x/2 by ring,
            Real.cos_add,Real.cos_sub]
          ring
        rw [(im_deriv p x).deriv,he]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hq)
          (by nlinarith only [mul_nonneg hA hB])
      have hh := ha (show (0:ℝ) ∈ Set.Icc 0 4 from ⟨le_rfl,by norm_num⟩)
        (show t ∈ Set.Icc 0 4 from ⟨ht,h4⟩) ht
      simpa [bernIm] using hh
    · have h3 : (p*t)^3 ≤ p*t := by
        have h := mul_le_mul_of_nonneg_right hy2 hy
        nlinarith only [h,hy2]
      have hsin := (abs_le.mp (Real.abs_sub_sin_le (p*t))).2
      rw [abs_of_nonneg hy] at hsin
      have hs : p*t/2 ≤ Real.sin (p*t) := by
        nlinarith only [hsin,h3,hy]
      have hqt : 1 ≤ (1-p)*t/2 := by
        have h := mul_le_mul_of_nonneg_right
          (show (1:ℝ)/2 ≤ 1-p by linarith) ht
        linarith
      have hqsin := mul_le_mul_of_nonneg_left hs hq
      have hprod := mul_le_mul_of_nonneg_left hqt hp
      have hpos : p ≤ (1-p)*Real.sin (p*t) := by
        nlinarith only [hqsin,hprod]
      have hneg := mul_le_mul_of_nonneg_left (Real.sin_le_one ((1-p)*t)) hp
      rw [bernIm,show -p*t = -(p*t) by ring,Real.sin_neg]
      linarith only [hpos,hneg]

def logistic (x : ℝ) : ℝ := 1/(1+Real.exp x)

theorem logistic_bounds (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ logistic x ∧ logistic x ≤ 1/2 ∧
      logistic x*x ≤ 1-2*logistic x := by
  let p := logistic x
  have hp : 0 ≤ p := by dsimp [p,logistic]; positivity
  have hd : 1+Real.exp x ≠ 0 := by positivity
  have hden : p*(1+Real.exp x) = 1 := by
    dsimp [p,logistic]
    field_simp
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hp
  have hb : p*x ≤ 1-2*p := by nlinarith only [hden,hh]
  exact ⟨hp,by linarith [mul_nonneg hp hx],hb⟩

theorem logistic_bit_signs (x beta : ℝ) (hx : 0 ≤ x)
    (hb : 0 ≤ beta) (hb' : beta ≤ 1/4) :
    0 ≤ bernRe (logistic x) (beta*x) ∧
      bernIm (logistic x) (beta*x) ≤ 0 := by
  obtain ⟨hp,hp',hpx⟩ := logistic_bounds x hx
  have htx : beta*x ≤ x := by
    simpa using mul_le_mul_of_nonneg_right (show beta ≤ 1 by linarith) hx
  exact bit_signs _ _ hp hp' (mul_nonneg hb hx)
    ((mul_le_mul_of_nonneg_left htx hp).trans hpx)

theorem probability_exp (x : ℝ) :
    probability (Real.exp (-x)) = logistic x := by
  unfold probability logistic
  rw [Real.exp_neg]
  have he : Real.exp x ≠ 0 := Real.exp_ne_zero _
  have hd : 1+Real.exp x ≠ 0 := by positivity
  have hi : 1+(Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp
  <;> ring

theorem layer_logistic (a : Layer) (lam : ℝ) (hw : 0 ≤ a.stride)
    (hz : a.tilt = Real.exp (-(lam*a.stride))) :
    ∀ b ∈ layerBits a, 0 ≤ b.2 ∧ b.1 = logistic (lam*b.2) := by
  intro b hb
  unfold layerBits at hb
  rcases List.mem_append.mp hb with h | h
  · obtain rfl := eq_of_replicate_mem _ _ _ h
    exact ⟨hw,by rw [hz,probability_exp]⟩
  · obtain rfl := eq_of_replicate_mem _ _ _ h
    refine ⟨by positivity,?_⟩
    change probability (a.tilt^2) = logistic (lam*(2*a.stride))
    rw [hz,pow_two,← Real.exp_add,
      show -(lam*a.stride) + -(lam*a.stride) = -(lam*(2*a.stride)) by ring,
      probability_exp]

theorem path_logistic (l : List Layer) (lam : ℝ)
    (h : ∀ a ∈ l, 0 ≤ a.stride ∧ a.tilt = Real.exp (-(lam*a.stride))) :
    ∀ b ∈ pathBits l, 0 ≤ b.2 ∧ b.1 = logistic (lam*b.2) := by
  induction l with
  | nil => simp [pathBits]
  | cons a l ih =>
    intro b hb
    rw [pathBits,List.mem_append] at hb
    exact hb.elim
      (layer_logistic a lam (h a (by simp)).1 (h a (by simp)).2 b)
      (ih (fun a ha => h a (by simp [ha])) b)

theorem dyadic_logistic (m d q : ℕ) (lam : ℝ) (lag : ℕ → ℕ) :
    ∀ b ∈ pathBits (dyadicLayers m d q (Real.exp (-lam)) lag),
      0 ≤ b.2 ∧ b.1 = logistic (lam*b.2) := by
  apply path_logistic _ lam
  intro a ha
  unfold dyadicLayers at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  constructor
  · positivity
  · change (Real.exp (-lam))^(2^i:ℕ) =
      Real.exp (-(lam*(2:ℝ)^i))
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

def literalFactors (m d q : ℕ) (lam theta : ℝ) (lag : ℕ → ℕ) : List Factor :=
  (pathBits (dyadicLayers m d q (Real.exp (-lam)) lag)).map
    (fun a => bernoulli a.1 (a.2*theta))

theorem literal_valid_signs (m d q : ℕ) (lam theta : ℝ) (lag : ℕ → ℕ)
    (hlam : 0 < lam) (ht : 0 ≤ theta) (ht' : theta ≤ lam/4) :
    ∀ f ∈ literalFactors m d q lam theta lag,
      Valid f ∧ (0 ≤ f.re ∧ f.im ≤ 0) := by
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hw,he⟩ := dyadic_logistic m d q lam lag a ha
  obtain ⟨hp,hp',_⟩ := logistic_bounds (lam*a.2) (mul_nonneg hlam.le hw)
  refine ⟨valid_bernoulli _ _ (he.symm ▸ hp)
    (by rw [he]; linarith),?_⟩
  have hb : 0 ≤ theta/lam := div_nonneg ht hlam.le
  have hb' : theta/lam ≤ 1/4 := (div_le_iff₀ hlam).2 (by linarith)
  have heq : theta/lam*(lam*a.2) = a.2*theta := by
    field_simp [hlam.ne']
    <;> ring
  have hs := logistic_bit_signs (lam*a.2) (theta/lam)
    (mul_nonneg hlam.le hw) hb hb'
  rw [heq,← he] at hs
  exact hs

/-- Actual dyadic multiplicities, retained damping and shifted
one-sided error. X is the scaled conditional deficit; the later
source-identity and expectation proof must supply its actual value
and nonnegativity. No independence of the lags is assumed here. -/
theorem literal_shifted_lower (m d q : ℕ) (lam theta X : ℝ)
    (lag : ℕ → ℕ) (hlam : 0 < lam) (ht : 0 ≤ theta)
    (ht' : theta ≤ lam/4) (hX : 0 ≤ X) :
    let l := literalFactors m d q lam theta lag
    let phase := (4-X)*(theta/lam)
    Real.cos phase * gaussProd l -
      (retained 1 l * sumE l + retained 2 l * pairI l +
        (theta/lam)*max 0 (X-4)*(retained 1 l * sumI l)) ≤
      Real.cos phase * (product l).re - Real.sin phase * (product l).im := by
  dsimp only
  let l := literalFactors m d q lam theta lag
  have hv (f : Factor) (hf : f ∈ l) : Valid f :=
    (literal_valid_signs m d q lam theta lag hlam ht ht' f hf).1
  have hs (f : Factor) (hf : f ∈ l) : 0 ≤ f.re ∧ f.im ≤ 0 :=
    (literal_valid_signs m d q lam theta lag hlam ht ht' f hf).2
  have hb : 0 ≤ theta/lam := div_nonneg ht hlam.le
  have hb' : theta/lam ≤ 1/4 := (div_le_iff₀ hlam).2 (by linarith)
  have hu : (4-X)*(theta/lam) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 4-X ≤ 4 by linarith) hb
    linarith
  have hc := clipped_phase (4-X) (theta/lam) hb hu
  rw [show -(4-X) = X-4 by ring] at hc
  have hm := mul_le_mul_of_nonneg_right hc
    (mul_nonneg (retained_nonneg l hv 1) (raw_nonneg l hv).1)
  have hh := rotated_lower l hv hs ((4-X)*(theta/lam))
  linarith only [hh,hm]

end
end Swarm.BBFM7.RetainedFourier.LogisticSigns
