import Swarm.Contributions.BBFM7ActualGaussianReserveTransport
import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Exact lattice multiplier and truncation transport for the actual
rescaled Gaussian mixture. This is the full Gaussian contribution
to the signed moderate-tilt Fourier integral, not an approximation
on sampled rows. -/
open Finset MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.ActualRescaledGaussian
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided RetainedFourier.SourceTaylor
open RetainedFourier.LogisticSigns ActualSignedArc128
open ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open OuterReferenceMoments OuterDependentMoments OuterFourierDamping

noncomputable section
set_option maxHeartbeats 2000000

-- These two private lemmas are copied from the audited #410 module.
private lemma quad_sub_two_one_sub_cos_bounds (x : ℝ) :
    0 ≤ x ^ 2 - 2 * (1 - Real.cos x) ∧ x ^ 2 - 2 * (1 - Real.cos x) ≤ x ^ 4 / 12 := by
  constructor
  · have h := Real.one_sub_sq_div_two_le_cos (x := x)
    linarith only [h]
  · -- Prove cos x <= 1 - x^2/2 + x^4/24 for all x (even function, sufficient for x >= 0)
    have hcos_ub : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
      intro t ht
      -- f4(t) = 1 - t^2/2 + t^4/24 - cos t >= 0 on [0, ∞) via iterated monotonicity
      have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := by
        intro u hu
        have hm : MonotoneOn (fun y => y - Real.sin y) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)).differentiableAt.differentiableWithinAt)
            (fun y _ => by
              have hd : HasDerivAt (fun z => z - Real.sin z) (1 - Real.cos y) y :=
                (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)
              rw [hd.deriv]
              linarith [Real.cos_le_one y])
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 2 / 2 - (1 - Real.cos u) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 2 y).div_const 2).sub
              ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 2 / 2 - (1 - Real.cos z)) (y - Real.sin y) y := by
                exact (((hasDerivAt_pow 2 y).div_const 2).sub
                  ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h1 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 3 / 6 - (u - Real.sin u) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 3 / 6 - (y - Real.sin y)) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 3 y).div_const 6).sub
              ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 3 / 6 - (z - Real.sin z))
                  (y ^ 2 / 2 - (1 - Real.cos y)) y := by
                exact (((hasDerivAt_pow 3 y).div_const 6).sub
                  ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h2 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h4 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 4 / 24 - (u ^ 2 / 2 - (1 - Real.cos u)) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 4 / 24 - (y ^ 2 / 2 - (1 - Real.cos y))) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 4 y).div_const 24).sub
              (((hasDerivAt_pow 2 y).div_const 2).sub
                ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 4 / 24 - (z ^ 2 / 2 - (1 - Real.cos z)))
                  (y ^ 3 / 6 - (y - Real.sin y)) y := by
                exact (((hasDerivAt_pow 4 y).div_const 24).sub
                  (((hasDerivAt_pow 2 y).div_const 2).sub
                    ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h3 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      linarith only [h4 t ht]
    have h := hcos_ub |x| (abs_nonneg x)
    have hx4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [Real.cos_abs, sq_abs, hx4] at h
    linarith only [h]


private lemma continuous_jointExpect :
    ∀ (d m a b : ℕ) (z : ℝ) (f : ℝ → (ℕ → ℕ) → ℝ),
      (∀ l, Continuous (fun t => f t l)) →
      Continuous (fun t => jointExpect d m a b z (f t)) := by
  intro d
  induction d with
  | zero => intro m a b z f hf; simp only [jointExpect]; exact hf _
  | succ d ih =>
    intro m a b z f hf
    simp only [jointExpect, conditional, weighted]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ih _ _ _ _ (fun t tail => f t (consLag (m - a + j) tail)) (fun tail => hf _)))).div_const _


lemma normalized_curve_eq (d m k : ℕ) (z V s : ℝ) (hz : 0 ≤ z) (hV : 0 < V) :
    normalizedCurve d m z V k s =
      s^2*mixGaussian d m z (s/Real.sqrt V) k := by
  unfold normalizedCurve mixGaussian
  have hpt : ∀ l : ℕ → ℕ,
      gc (normalizedA d m z V l/2) (normalizedB d m z V k l) 2 s =
        s^2*shiftedGaussian (actualBits d m z l) (s/Real.sqrt V) (k:ℝ) := by
    intro l
    unfold gc normalizedA normalizedB shiftedGaussian
    have hexp : -(bitsVariance (actualBits d m z l)/V/2)*s^2 =
        -(bitsVariance (actualBits d m z l)*(s/Real.sqrt V)^2/2) := by
      rw [div_pow,Real.sq_sqrt hV.le]
      field_simp [hV.ne']
    have hcos : (bitsMean (actualBits d m z l)-(k:ℝ))/Real.sqrt V*s =
        (bitsMean (actualBits d m z l)-(k:ℝ))*(s/Real.sqrt V) := by ring
    rw [hexp,hcos]
    ring
  simp only [hpt]
  exact joint_scale d m m 0 le_rfl z hz (s^2) _

lemma mixture_cont (d m k : ℕ) (z : ℝ) :
    Continuous (fun t => mixGaussian d m z t k) :=
  continuous_jointExpect d m m 0 z
    (fun t l => shiftedGaussian (actualBits d m z l) t (k:ℝ))
    (fun l => by unfold shiftedGaussian; fun_prop)

lemma mixture_abs_reserve (d m k : ℕ) (z t : ℝ) (hz : 0 ≤ z) :
    |mixGaussian d m z t k| ≤
      Real.exp (-(varianceReserve d m z*t^2/2)) := by
  let U := Real.exp (-(varianceReserve d m z*t^2/2))
  have hpw : ∀ l : ℕ → ℕ, CapOK d m l →
      |shiftedGaussian (actualBits d m z l) t (k:ℝ)| ≤ U := by
    intro l hl
    unfold shiftedGaussian
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have hvar := actual_variance_ge_reserve d m z l hl
    have he : Real.exp (-(bitsVariance (actualBits d m z l)*t^2/2)) ≤ U := by
      dsimp [U]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hvar (sq_nonneg t)
      linarith only [h]
    calc
      _ ≤ 1*Real.exp (-(bitsVariance (actualBits d m z l)*t^2/2)) :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = _ := one_mul _
      _ ≤ _ := he
  have hhi := joint_mono_cap d m m 0 le_rfl z hz _ (fun _ => U)
    (fun l hl => (le_abs_self _).trans (hpw l hl))
  have hlo := joint_mono_cap d m m 0 le_rfl z hz (fun _ => -U) _
    (fun l hl => (abs_le.mp (hpw l hl)).1)
  rw [joint_const d m m 0 le_rfl z hz] at hhi hlo
  exact abs_le.mpr ⟨hlo,hhi⟩

def gaussianDamp (d m : ℕ) (z : ℝ) : ℝ :=
  varianceReserve d m z/(2*refVariance d m z)

def gaussianTail (d m : ℕ) (z a : ℝ) : ℝ :=
  ∫ s in Ioi (Real.sqrt (refVariance d m z)*a),
    s^2*Real.exp (-(gaussianDamp d m z)*s^2)

def latticeDefect (d m : ℕ) (z : ℝ) : ℝ :=
  (1/(12*refVariance d m z))*
    ∫ s in Ioi (0:ℝ), s^4*Real.exp (-(gaussianDamp d m z)*s^2)

/-- Full normalized Gaussian curvature on the finite low arc, with
the exact signed lattice-defect payment and the omitted Gaussian
tail. These are the positive one-dimensional scalar integrals
already bounded by the moderate cell evaluator. -/
theorem actual_gaussian_low_arc (d m k : ℕ) (z a c : ℝ)
    (hd : 0 < d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 1)
    (ha : 0 ≤ a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hres : (16/25)*c*refVariance d m z ≤ varianceReserve d m z) :
    Real.sqrt (Real.pi/2)/(c*Real.sqrt c)*gaussianBracket d m k z c -
      gaussianTail d m z a - latticeDefect d m z ≤
      (refVariance d m z*Real.sqrt (refVariance d m z))*
        (∫ t in (0:ℝ)..a, 2*(1-Real.cos t)*mixGaussian d m z t k) := by
  let V := refVariance d m z
  let r := Real.sqrt V
  let D := gaussianDamp d m z
  let b := r*a
  let M := fun s => mixGaussian d m z (s/r) k
  let F := normalizedCurve d m z V k
  let G := fun s => 2*V*(1-Real.cos (s/r))*M s
  let H := fun s : ℝ => (1/(12*V))*(s^4*Real.exp (-D*s^2))
  let T := fun s : ℝ => s^2*Real.exp (-D*s^2)
  have hV : 0 < V := refVariance_pos' d m z hd hm hz hz1
  have hr : 0 < r := Real.sqrt_pos.mpr hV
  have hr2 : r^2=V := Real.sq_sqrt hV.le
  have hD : 0 < D := by
    have hR := reserve_pos' d m z hd hm hz hz1
    dsimp [D,gaussianDamp]
    positivity
  have hb : 0 ≤ b := mul_nonneg hr.le ha
  have hM : Continuous M := (mixture_cont d m k z).comp (continuous_id.div_const _)
  have hF : ∀ s, F s=s^2*M s :=
    fun s => normalized_curve_eq d m k z V s hz.le hV
  have hFc : Continuous F := by
    have he : F=fun s => s^2*M s := funext hF
    rw [he]
    exact (continuous_pow 2).mul hM
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hHc : Continuous H := by dsimp [H]; fun_prop
  have hbound : ∀ s, |M s|≤Real.exp (-D*s^2) := by
    intro s
    have h := mixture_abs_reserve d m k z (s/r) hz.le
    have he : -(varianceReserve d m z*(s/r)^2/2) = -D*s^2 := by
      rw [div_pow,hr2]
      dsimp [D,gaussianDamp]
      field_simp [hV.ne']
      dsimp [V]
      rw [mul_div_cancel_right₀ _ hV.ne']
    rw [he] at h
    exact h
  have hFbound : ∀ s, |F s|≤T s := by
    intro s
    rw [hF,abs_mul,abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left (hbound s) (sq_nonneg s)
  have hTi : IntegrableOn T (Ioi (0:ℝ)) := gauss_moment_integrable hD 2
  have hFi : IntegrableOn F (Ioi (0:ℝ)) := by
    refine hTi.mono' hFc.aestronglyMeasurable (ae_of_all _ (fun s => ?_))
    rw [Real.norm_eq_abs]
    exact hFbound s
  have hHi : IntegrableOn H (Ioi (0:ℝ)) := (gauss_moment_integrable hD 4).const_mul _
  have hpw : ∀ s, F s-H s≤G s := by
    intro s
    let t := s/r
    have h := quad_sub_two_one_sub_cos_bounds t
    have h1 := mul_le_mul_of_nonneg_left h.1 hV.le
    have h2 := mul_le_mul_of_nonneg_left h.2 hV.le
    have hs : V*t^2=s^2 := by
      dsimp [t]
      rw [div_pow,hr2]
      field_simp [hV.ne']
    have hs4 : V*(t^4/12)=s^4/(12*V) := by
      dsimp [t]
      have h4 : r^4=V^2 := by rw [show r^4=(r^2)^2 by ring,hr2]
      rw [div_pow,h4]
      field_simp [hV.ne']
    have hdef0 : 0≤s^2-2*V*(1-Real.cos t) := by nlinarith only [h1,hs]
    have hdef : s^2-2*V*(1-Real.cos t)≤s^4/(12*V) := by
      nlinarith only [h2,hs,hs4]
    have hspos : 0 ≤ s^4/(12*V) := by
      dsimp [V]
      positivity
    have hpay := (mul_le_mul_of_nonneg_left (le_abs_self (M s)) hdef0).trans
      (mul_le_mul hdef (hbound s) (abs_nonneg _) hspos)
    rw [hF]
    change s^2*M s-(1/(12*V))*(s^4*Real.exp (-D*s^2))≤
      2*V*(1-Real.cos t)*M s
    rw [show 1/(12*V)*(s^4*Real.exp (-D*s^2)) =
      s^4/(12*V)*Real.exp (-D*s^2) by ring]
    nlinarith only [hpay]
  have hlow : (∫ s in (0:ℝ)..b,F s)-(∫ s in (0:ℝ)..b,H s)≤
      ∫ s in (0:ℝ)..b,G s := by
    rw [←intervalIntegral.integral_sub (hFc.intervalIntegrable _ _) (hHc.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on hb
      ((hFc.sub hHc).intervalIntegrable _ _) (hGc.intervalIntegrable _ _)
      (fun s _ => hpw s)
  have hdef_int : (∫ s in (0:ℝ)..b,H s)≤latticeDefect d m z := by
    rw [intervalIntegral.integral_of_le hb]
    have h : (∫ s in Ioc (0:ℝ) b,H s) ≤ ∫ s in Ioi (0:ℝ),H s :=
      setIntegral_mono_set hHi
        (ae_of_all _ (fun s => by dsimp [H]; positivity))
        (Filter.Eventually.of_forall (fun s hs => hs.1))
    calc
      _ ≤ ∫ s in Ioi (0:ℝ), H s := h
      _ = _ := by unfold latticeDefect; dsimp [H,D,V]; rw [integral_const_mul]
  have hsplit : (∫ s in Ioi (0:ℝ),F s)=
      (∫ s in (0:ℝ)..b,F s)+(∫ s in Ioi b,F s) := by
    rw [intervalIntegral.integral_of_le hb,
      ←setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hFi.mono_set Ioc_subset_Ioi_self) (hFi.mono_set (Ioi_subset_Ioi hb)),
      Set.Ioc_union_Ioi_eq_Ioi hb]
  have htail : (∫ s in Ioi b,F s)≤gaussianTail d m z a := by
    change _≤∫ s in Ioi b,T s
    apply setIntegral_mono_on (hFi.mono_set (Ioi_subset_Ioi hb))
      (hTi.mono_set (Ioi_subset_Ioi hb)) measurableSet_Ioi
    intro s _
    exact (le_abs_self _).trans (hFbound s)
  have hmain := actual_gaussian_at_scale d m k z c hz hz1 hV hc hc1 hres
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := a) (c := r) G
  simp only [mul_zero] at hcomp
  have hsub : (∫ s in (0:ℝ)..b,G s)=
      (V*r)*(∫ t in (0:ℝ)..a,2*(1-Real.cos t)*mixGaussian d m z t k) := by
    have hinv : (∫ s in (0:ℝ)..b,G s)=r*∫ t in (0:ℝ)..a,G (r*t) := by
      dsimp [b]
      rw [hcomp hr.ne',smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    calc
      _ = r*∫ t in (0:ℝ)..a,G (r*t) := hinv
      _ = ∫ t in (0:ℝ)..a,r*G (r*t) := by
        rw [intervalIntegral.integral_const_mul]
      _ = ∫ t in (0:ℝ)..a,(V*r)*
          (2*(1-Real.cos t)*mixGaussian d m z t k) := by
        apply intervalIntegral.integral_congr
        intro t _
        have he : r*t/r=t := by field_simp [hr.ne']
        dsimp [G,M]
        rw [he]
        ring
      _ = (V*r)*(∫ t in (0:ℝ)..a,2*(1-Real.cos t)*mixGaussian d m z t k) := by
        rw [intervalIntegral.integral_const_mul]
  change Real.sqrt (Real.pi/2)/(c*Real.sqrt c)*gaussianBracket d m k z c≤
    ∫ s in Ioi (0:ℝ),F s at hmain
  rw [hsplit] at hmain
  rw [hsub] at hlow
  linarith only [hmain,htail,hdef_int,hlow]

theorem actual_gaussian_low_arc_automatic (d m k : ℕ) (z a : ℝ)
    (hd : 0 < d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 1)
    (ha : 0 ≤ a) :
    let c := reserveScale d m z
    Real.sqrt (Real.pi/2)/(c*Real.sqrt c)*gaussianBracket d m k z c -
      gaussianTail d m z a - latticeDefect d m z ≤
      (refVariance d m z*Real.sqrt (refVariance d m z))*
        (∫ t in (0:ℝ)..a,2*(1-Real.cos t)*mixGaussian d m z t k) := by
  dsimp only
  obtain ⟨hc,hc1,hres⟩ := reserveScale_spec d m z hd hm hz hz1
  exact actual_gaussian_low_arc d m k z a (reserveScale d m z) hd hm hz hz1 ha hc hc1 hres

end
end Swarm.BBFM7.ActualRescaledGaussian

#print axioms Swarm.BBFM7.ActualRescaledGaussian.actual_gaussian_low_arc_automatic
