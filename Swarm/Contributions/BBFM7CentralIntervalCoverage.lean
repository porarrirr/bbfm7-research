import BBFM.Binary.Results
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
The continuous-parameter coverage obligation of #162, section 7.
All means are scaled by the actual dyadic width W = 2^s. The
certificate's adjacent-tilt comparison and its two endpoints then
suffice without evaluating an irrational root or sampling original rows.
No curvature or certificate acceptance claim is made by this module.
-/

open Finset Set
open scoped BigOperators

namespace Swarm.BBFM7.CentralIntervalCoverage

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

noncomputable def logistic (x : ℝ) : ℝ := 1 / (1 + Real.exp x)

lemma logistic_antitone : Antitone logistic := by
  intro a b hab
  unfold logistic
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [Real.exp_le_exp.mpr hab])

lemma logistic_deriv (x : ℝ) :
    HasDerivAt logistic (-(Real.exp x) / (1 + Real.exp x)^2) x := by
  have heq : logistic = (fun y => (1 : ℝ)) / ((fun y => (1 : ℝ)) + Real.exp) := by
    ext y
    simp [logistic, Pi.div_apply, Pi.add_apply]
  rw [heq]
  simpa using
    (hasDerivAt_const x (1 : ℝ)).div
      ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x))
      (by positivity : 1 + Real.exp x ≠ 0)

lemma logistic_deriv_bound (x : ℝ) :
    |-(Real.exp x) / (1 + Real.exp x)^2| ≤ 1/4 := by
  rw [abs_div, abs_neg, abs_of_nonneg (Real.exp_pos x).le,
    abs_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (by positivity : 0 < (1 + Real.exp x)^2)).2
  nlinarith only [sq_nonneg (Real.exp x - 1)]

/-- The sharp global Bernoulli-mean Lipschitz constant. -/
theorem logistic_lipschitz (x y : ℝ) :
    |logistic x - logistic y| ≤ |x-y|/4 := by
  have ordered (a b : ℝ) (hab : a ≤ b) :
      |logistic b - logistic a| ≤ (b-a)/4 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := a) (b := b) (f := logistic)
      (f' := fun x => -(Real.exp x) / (1 + Real.exp x)^2)
      (C := (1/4 : ℝ))
      (fun x _ => (logistic_deriv x).hasDerivWithinAt)
      (fun x _ => by
        rw [Real.norm_eq_abs]
        exact logistic_deriv_bound x)
      b ⟨hab, le_rfl⟩
    simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using h
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered y x h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm (logistic x) (logistic y)]
    exact ordered x y h

noncomputable def width (s : ℕ) : ℝ := (2 : ℝ)^s

noncomputable def stride (s i : ℕ) : ℝ := (2 : ℝ)^i / width s

lemma width_pos (s : ℕ) : 0 < width s := by unfold width; positivity

lemma width_cast (s : ℕ) : ((2^s : ℕ) : ℝ) = width s := by
  simp [width]

lemma stride_pos (s i : ℕ) : 0 < stride s i := by unfold stride width; positivity

lemma stride_add (s i : ℕ) : stride s (s+i) = stride 0 i := by
  unfold stride width
  rw [pow_add]
  simp only [pow_zero, div_one]
  field_simp <;> ring

lemma geom_sum_two (s : ℕ) :
    (∑ i ∈ range s, (2 : ℝ)^i) = (2 : ℝ)^s - 1 := by
  induction s with
  | zero => norm_num
  | succ s ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma sum_stride_le (s : ℕ) : (∑ i ∈ range s, stride s i) ≤ 1 := by
  simp only [stride, ← Finset.sum_div, geom_sum_two]
  apply (div_le_iff₀ (width_pos s)).2
  unfold width
  linarith

/-- The actual finite reference summands, expressed in coarse units. -/
noncomputable def meanTerm (m s i : ℕ) (t : ℝ) : ℝ :=
  2 * ((m / 2^i : ℕ) : ℝ) * stride s i * logistic (stride s i*t)

noncomputable def scaledMean (m s n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, meanTerm m s i t

noncomputable def fineMean (m s : ℕ) (t : ℝ) : ℝ := scaledMean m s s t

lemma mean_antitone (m s n : ℕ) : Antitone (scaledMean m s n) := by
  intro a b hab
  unfold scaledMean
  apply sum_le_sum
  intro i _
  unfold meanTerm
  apply mul_le_mul_of_nonneg_left
    (logistic_antitone (mul_le_mul_of_nonneg_left hab (stride_pos s i).le))
  exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (stride_pos s i).le

lemma floor_product (m s i : ℕ) :
    ((m / 2^i : ℕ) : ℝ) * stride s i ≤ (m:ℝ)/width s := by
  have hn : (m / 2^i) * 2^i ≤ m := Nat.div_mul_le_self m (2^i)
  have hr : ((m / 2^i : ℕ) : ℝ) * (2:ℝ)^i ≤ (m:ℝ) := by
    exact_mod_cast hn
  unfold stride
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hr (width_pos s).le

lemma term_lipschitz (m s i : ℕ) (t u : ℝ) :
    |meanTerm m s i t - meanTerm m s i u| ≤
      ((m:ℝ)/width s/2 * |t-u|) * stride s i := by
  have hs := (stride_pos s i).le
  have hscale : 2*((m / 2^i : ℕ):ℝ)*stride s i ≤ 2*((m:ℝ)/width s) := by
    linarith only [floor_product m s i]
  have hl := logistic_lipschitz (stride s i*t) (stride s i*u)
  rw [← mul_sub, abs_mul, abs_of_nonneg hs] at hl
  unfold meanTerm
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (stride_pos s i).le :
    0 ≤ 2*((m / 2^i : ℕ):ℝ)*stride s i)]
  calc
    _ ≤ (2*((m:ℝ)/width s))*(stride s i*|t-u|/4) :=
      mul_le_mul hscale hl (abs_nonneg _) (mul_nonneg (by norm_num)
        (div_nonneg (Nat.cast_nonneg m) (width_pos s).le))
    _ = _ := by ring

/-- Actual fine mean drift: the infinite scale parameter disappears. -/
theorem fine_lipschitz (m s : ℕ) (t u : ℝ) :
    |fineMean m s t - fineMean m s u| ≤ ((m:ℝ)/width s/2)*|t-u| := by
  let A := (m:ℝ)/width s/2 * |t-u|
  have hA : 0 ≤ A := mul_nonneg
    (div_nonneg (div_nonneg (Nat.cast_nonneg m) (width_pos s).le) (by norm_num))
    (abs_nonneg _)
  unfold fineMean scaledMean
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range s, |meanTerm m s i t - meanTerm m s i u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range s, A * stride s i :=
      sum_le_sum (fun i _ => term_lipschitz m s i t u)
    _ = A * (∑ i ∈ range s, stride s i) := by rw [Finset.mul_sum]
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left (sum_stride_le s) hA
    _ = _ := by simp [A]

lemma mantissa_bounds (m s : ℕ) :
    ((m/2^s : ℕ):ℝ) ≤ (m:ℝ)/width s ∧
      (m:ℝ)/width s < ((m/2^s : ℕ):ℝ)+1 := by
  have hw : 0 < (2:ℕ)^s := by positivity
  have hd : (m/2^s)*2^s+m%2^s = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m (2^s)
  have hmod := Nat.mod_lt m hw
  have hlo : (m/2^s)*2^s ≤ m := Nat.div_mul_le_self _ _
  have hhi : m < (m/2^s+1)*2^s := by rw [Nat.add_mul, one_mul]; omega
  constructor
  · apply (le_div_iff₀ (width_pos s)).2
    rw [← width_cast]
    exact_mod_cast hlo
  · apply (div_lt_iff₀ (width_pos s)).2
    rw [← width_cast]
    exact_mod_cast hhi

lemma log_step (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) :
    |(-Real.log a)-(-Real.log b)| ≤ (a-b)/b := by
  have ha := hb.trans_le hab
  have hm := Real.log_le_log hb hab
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have he : a/b-1 = (a-b)/b := by field_simp [hb.ne'] <;> ring
  rw [he] at h
  rw [abs_of_nonpos (show -Real.log a - -Real.log b ≤ 0 by linarith only [hm])]
  linarith only [h]

/-- Rational adjacent-tilt bound of the actual central certificate. -/
theorem fine_rational_step (m s : ℕ) (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) :
    |fineMean m s (-Real.log a)-fineMean m s (-Real.log b)| ≤
      (((m/2^s:ℕ):ℝ)+1)/2*(a-b)/b := by
  have h := fine_lipschitz m s (-Real.log a) (-Real.log b)
  have hM := (mantissa_bounds m s).2
  have hlog := log_step a b hb hab
  calc
    _ ≤ ((m:ℝ)/width s/2)*|(-Real.log a)-(-Real.log b)| := h
    _ ≤ (((m/2^s:ℕ):ℝ)+1)/2*((a-b)/b) :=
      mul_le_mul (by linarith only [hM]) hlog (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The coarse part is literally the mean of the floor-reduced row. -/
theorem scaledMean_split (m s d : ℕ) (t : ℝ) :
    scaledMean m s (s+d) t = fineMean m s t + scaledMean (m/2^s) 0 d t := by
  unfold fineMean scaledMean
  rw [Finset.sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold meanTerm
  rw [stride_add, Nat.div_div_eq_div_mul, pow_add]

lemma log_range (m s : ℕ) (hlo : 256 ≤ m/2^s) (hhi : m/2^s < 512) :
    Nat.log 2 m + 1 = s+9 := by
  have hm : (2:ℕ)^s * 256 ≤ m := by
    have h := Nat.mul_le_mul_right (2^s) hlo
    have h' := Nat.div_mul_le_self m (2^s)
    rw [Nat.mul_comm (2^s) 256]
    exact h.trans h'
  have hm' : m < (2:ℕ)^s * 512 := by
    have hw : 0 < (2:ℕ)^s := by positivity
    have hd : (m/2^s)*2^s+m%2^s = m := by
      simpa [Nat.mul_comm] using Nat.div_add_mod m (2^s)
    have hr := Nat.mod_lt m hw
    have h := Nat.mul_le_mul_right (2^s) (show m/2^s+1 ≤ 512 by omega)
    rw [Nat.add_mul, one_mul] at h
    rw [Nat.mul_comm (2^s) 512]
    omega
  have hl : Nat.log 2 m = s+8 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]
      norm_num
      exact hm
    · rw [show s+8+1 = s+9 by omega, pow_add]
      norm_num
      exact hm'
  omega

/-- The endpoint series used by the external certificate is a lower
bound, not a floating evaluation of the logarithm. -/
theorem log_partial_lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ i ∈ range n, x^(i+1)/((i:ℝ)+1)) ≤ -Real.log (1-x) := by
  let F : ℝ → ℝ := fun u =>
    (∑ i ∈ range n, u^(i+1)/((i:ℝ)+1)) + Real.log (1-u)
  have hD (u : ℝ) (hu : u < 1) : HasDerivAt F (-u^n/(1-u)) u := by
    have H : HasDerivAt F
        ((∑ i ∈ range n, ↑(i+1)*u^i/((i:ℝ)+1))+(-1)/(1-u)) u :=
      .add (.fun_sum fun i _ => (hasDerivAt_pow (i+1) u).div_const ((i:ℝ)+1))
        (((hasDerivAt_id u).const_sub _).log (sub_ne_zero.2 hu.ne'))
    convert H using 1
    calc
      -u^n/(1-u) = (∑ i ∈ range n, u^i) + -1/(1-u) := by
        simp [field, geom_sum_eq hu.ne, sub_ne_zero.2 hu.ne, sub_ne_zero.2 hu.ne']
        <;> ring
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro i _
        rw [Nat.cast_succ, mul_div_cancel_left₀ _ (Nat.cast_add_one_pos i).ne']
  have ha : AntitoneOn F (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    · intro u hu
      exact (hD u (hu.2.trans_lt hx1)).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (hD u (hu.2.trans hx1)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hD u (hu.2.trans hx1)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (pow_nonneg hu.1.le _)) (by linarith [hu.2])
  have h := ha (show (0:ℝ) ∈ Set.Icc 0 x from ⟨le_rfl,hx⟩)
    (show x ∈ Set.Icc 0 x from ⟨hx,le_rfl⟩) hx
  have hzero : F 0 = 0 := by simp [F]
  rw [hzero] at h
  dsimp [F] at h
  linarith only [h]

/-- No monotonicity of fitted mode-minus-gamma is required. A chain of
closed intervals covers every point between the last lower and first
upper endpoints. -/
theorem chain_cover (lo hi : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ i < N, lo i ≤ hi (i+1))
    (k : ℝ) (hklo : lo N ≤ k) (hkhi : k ≤ hi 0) :
    ∃ i ≤ N, lo i ≤ k ∧ k ≤ hi i := by
  induction N with
  | zero => exact ⟨0,le_rfl,hklo,hkhi⟩
  | succ N ih =>
    by_cases h : lo N ≤ k
    · obtain ⟨i,hiN,h1,h2⟩ := ih (fun i hi => hstep i (by omega)) h
      exact ⟨i,by omega,h1,h2⟩
    · exact ⟨N+1,le_rfl,hklo,(le_of_lt (lt_of_not_ge h)).trans
        (hstep N (by omega))⟩

/-- The exact rational certificate yields a continuous interval of all
normalized indices, for every compatible original row. b is xi-gamma,
h is the radius in coarse units. The endpoint and overlap hypotheses
are precisely the scalar comparisons of #162, not source LC premises. -/
theorem central_coverage (m s N : ℕ)
    (hMlo : 256 ≤ m/2^s) (hMhi : m/2^s < 512)
    (y b h : ℕ → ℝ)
    (hy : ∀ i ≤ N, 0 < y i)
    (hy0 : y 0 = 1) (hyN : y N ≤ 1)
    (hdown : ∀ i < N, y (i+1) ≤ y i)
    (hstep : ∀ i < N, |b i-b (i+1)| +
      (((m/2^s:ℕ):ℝ)+1)/2*(y i-y (i+1))/y (i+1) ≤ h i+h (i+1))
    (hstart : |scaledMean (m/2^s) 0 9 0-b 0|+1 ≤ h 0)
    (htilt : 128/((m/2^s:ℕ):ℝ) ≤
      ∑ i ∈ range 12, (1-y N)^(i+1)/((i:ℝ)+1))
    (hend : b N-h N ≤ scaledMean (m/2^s) 0 9 (-Real.log (y N)) -
      5*(((m/2^s:ℕ):ℝ)+1)/128)
    (q k : ℝ) (hq : 0 ≤ q)
    (hklo : scaledMean m s (Nat.log 2 m+1) (128/((m:ℝ)/width s)) -
      5*((m:ℝ)/width s)/128 ≤ k)
    (hkhi : k ≤ scaledMean m s (Nat.log 2 m+1) 0-q/(2*width s)) :
    ∃ i ≤ N, |k-(fineMean m s (-Real.log (y i))+b i)| ≤ h i := by
  let C : ℕ → ℝ := fun i => fineMean m s (-Real.log (y i))+b i
  have hlog := log_range m s hMlo hMhi
  have hsplit (t : ℝ) := scaledMean_split m s 9 t
  have hMpos : 0 < ((m/2^s:ℕ):ℝ) := by
    exact_mod_cast (show 0 < m/2^s by omega)
  have hMc := mantissa_bounds m s
  have ht : 128/((m:ℝ)/width s) ≤ -Real.log (y N) := by
    have hseries := log_partial_lower (1-y N) (by linarith)
      (by linarith [hy N le_rfl]) 12
    have he : 1-(1-y N) = y N := by ring
    rw [he] at hseries
    have hfrac : 128/((m:ℝ)/width s) ≤ 128/((m/2^s:ℕ):ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hMpos hMc.1
    exact hfrac.trans (htilt.trans hseries)
  have hend' : C N-h N ≤ k := by
    have ha := mean_antitone m s s ht
    have hb := mean_antitone (m/2^s) 0 9 ht
    change fineMean m s (-Real.log (y N)) ≤
      fineMean m s (128/((m:ℝ)/width s)) at ha
    rw [hlog, hsplit] at hklo
    dsimp [C]
    linarith only [hend, ha, hb, hklo, hMc.2]
  have hstart' : k ≤ C 0+h 0 := by
    have h0 := le_abs_self (scaledMean (m/2^s) 0 9 0-b 0)
    have hq0 : 0 ≤ q/(2*width s) :=
      div_nonneg hq (mul_nonneg (by norm_num) (width_pos s).le)
    rw [hlog, hsplit] at hkhi
    dsimp [C]
    rw [hy0, Real.log_one, neg_zero]
    linarith only [hkhi,h0,hstart,hq0]
  have hchain : ∀ i < N, C i-h i ≤ C (i+1)+h (i+1) := by
    intro i hi
    have hd := fine_rational_step m s (y i) (y (i+1))
      (hy (i+1) (by omega)) (hdown i hi)
    have hf := le_abs_self
      (fineMean m s (-Real.log (y i))-fineMean m s (-Real.log (y (i+1))))
    have hb := le_abs_self (b i-b (i+1))
    dsimp [C]
    linarith only [hd,hf,hb,hstep i hi]
  obtain ⟨i,hi,h1,h2⟩ := chain_cover (fun i => C i-h i) (fun i => C i+h i)
    N hchain k hend' hstart'
  exact ⟨i,hi,abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩⟩


/-- Rational evaluation of the exact coarse reference mean. -/
noncomputable def rationalMean (M d : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d,
    2*((M/2^i:ℕ):ℝ)*(2:ℝ)^i*(y^(2^i:ℕ)/(1+y^(2^i:ℕ)))

lemma logistic_log_pow (y : ℝ) (hy : 0 < y) (n : ℕ) :
    logistic ((n:ℝ)*(-Real.log y)) = y^n/(1+y^n) := by
  unfold logistic
  rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hy]
  have hp : 0 < y^n := pow_pos hy n
  field_simp [ne_of_gt hp, show 1+y^n ≠ 0 by positivity] <;> ring

theorem coarse_rational (M d : ℕ) (y : ℝ) (hy : 0 < y) :
    scaledMean M 0 d (-Real.log y) = rationalMean M d y := by
  unfold scaledMean rationalMean
  apply Finset.sum_congr rfl
  intro i _
  unfold meanTerm
  have hs : stride 0 i = ((2^i:ℕ):ℝ) := by simp [stride,width]
  rw [hs, logistic_log_pow y hy (2^i)]
  push_cast <;> ring

lemma mean_zero (m s n : ℕ) :
    scaledMean m s n 0 =
      ((∑ i ∈ Finset.range n, (2:ℕ)^i*(m/2^i):ℕ):ℝ)/width s := by
  unfold scaledMean
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [meanTerm, stride, logistic] <;> ring

/-- The center in the certificate equals the protected polynomial's
center, including non-power-of-two original rows. -/
theorem actual_center (m s : ℕ) (hm : 0 < m) :
    scaledMean m s (Nat.log 2 m+1) 0 =
      (BinaryResearch.center (2*m):ℝ)/width s := by
  rw [mean_zero]
  have hlog : Nat.log 2 m < m := Nat.log_lt_self 2 hm.ne'
  have he : (∑ i ∈ Finset.range (Nat.log 2 m+1), (2:ℕ)^i*(m/2^i)) =
      BinaryResearch.center (2*m) := by
    calc
      _ = ∑ i ∈ Finset.range (2*m), (2:ℕ)^i*(m/2^i) := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi
        have hnot : ¬ i < Nat.log 2 m+1 := by simpa only [Finset.mem_range] using hi
        have hp : m < 2^i :=
          (Nat.log_lt_iff_lt_pow (by decide) hm.ne').1 (by omega)
        simp [Nat.div_eq_of_lt hp]
      _ = _ := by
        unfold BinaryResearch.center
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ', ← Nat.div_div_eq_div_mul, show 2*m/2=m by omega]
  rw [he]

noncomputable def referenceMean (m : ℕ) (N : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log 2 m+1),
    2*((m/2^i:ℕ):ℝ)*(2:ℝ)^i*logistic (N*(2:ℝ)^i/(m:ℝ))

/-- Exactly the physical mean used in the paper and in #188. -/
theorem scaled_reference (m s : ℕ) (hm : 0 < m) (N : ℝ) :
    scaledMean m s (Nat.log 2 m+1) (N/((m:ℝ)/width s)) =
      referenceMean m N/width s := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hw := width_pos s
  unfold scaledMean referenceMean
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold meanTerm stride
  have he : (2:ℝ)^i/width s*(N/((m:ℝ)/width s)) =
      N*(2:ℝ)^i/(m:ℝ) := by
    field_simp [ne_of_gt hmR,ne_of_gt hw] <;> ring
  rw [he]
  ring

/-- Source-facing form: only the precise rational endpoint and adjacent
comparisons are needed for every compatible physical index. -/
theorem actual_central_coverage (m s N : ℕ)
    (hMlo : 256 ≤ m/2^s) (hMhi : m/2^s < 512)
    (y b h : ℕ → ℝ)
    (hy : ∀ i ≤ N, 0 < y i)
    (hy0 : y 0 = 1) (hyN : y N ≤ 1)
    (hdown : ∀ i < N, y (i+1) ≤ y i)
    (hstep : ∀ i < N, |b i-b (i+1)| +
      (((m/2^s:ℕ):ℝ)+1)/2*(y i-y (i+1))/y (i+1) ≤ h i+h (i+1))
    (hstart : |(BinaryResearch.center (2*(m/2^s)):ℝ)-b 0|+1 ≤ h 0)
    (htilt : 128/((m/2^s:ℕ):ℝ) ≤
      ∑ i ∈ Finset.range 12, (1-y N)^(i+1)/((i:ℝ)+1))
    (hend : b N-h N ≤ rationalMean (m/2^s) 9 (y N) -
      5*(((m/2^s:ℕ):ℝ)+1)/128)
    (q k : ℝ) (hq : 0 ≤ q)
    (hklo : referenceMean m 128 - 5*(m:ℝ)/128 ≤ k)
    (hkhi : k ≤ (BinaryResearch.center (2*m):ℝ)-q/2) :
    ∃ i ≤ N, |k/width s-(fineMean m s (-Real.log (y i))+b i)| ≤ h i := by
  have hm : 0 < m := by
    have hl := Nat.div_mul_le_self m (2^s)
    have hp : 0 < (m/2^s)*(2^s) := Nat.mul_pos (by omega) (by positivity)
    omega
  have hMc : 0 < m/2^s := by omega
  have hc := actual_center (m/2^s) 0 hMc
  have hlog : Nat.log 2 (m/2^s)+1 = 9 := by
    have he := log_range (m/2^s) 0 (by simpa using hMlo) (by simpa using hMhi)
    simpa using he
  rw [hlog] at hc
  simp only [width,pow_zero,div_one] at hc
  have hstart' : |scaledMean (m/2^s) 0 9 0-b 0|+1 ≤ h 0 := by rwa [hc]
  have hend' : b N-h N ≤ scaledMean (m/2^s) 0 9 (-Real.log (y N)) -
      5*(((m/2^s:ℕ):ℝ)+1)/128 := by
    rw [coarse_rational _ _ _ (hy N le_rfl)]
    exact hend
  have hlow := div_le_div_of_nonneg_right hklo (width_pos s).le
  have hhigh := div_le_div_of_nonneg_right hkhi (width_pos s).le
  exact central_coverage m s N hMlo hMhi y b h hy hy0 hyN hdown hstep
    hstart' htilt hend' q (k/width s) hq (by
      rw [scaled_reference m s hm 128]
      have hw := width_pos s
      have he : (5:ℝ)*((m:ℝ)/width s)/128 = (5*(m:ℝ)/128)/width s := by
        field_simp [ne_of_gt hw]
      rw [he, ← sub_div]
      exact div_le_div_of_nonneg_right hklo hw.le) (by
      rw [actual_center m s hm]
      have hw := width_pos s
      rw [← div_div, ← sub_div]
      exact div_le_div_of_nonneg_right hkhi hw.le)

#print axioms coarse_rational
#print axioms actual_center
#print axioms actual_central_coverage

#print axioms fine_lipschitz
#print axioms fine_rational_step
#print axioms scaledMean_split
#print axioms log_partial_lower
#print axioms central_coverage

end Swarm.BBFM7.CentralIntervalCoverage
