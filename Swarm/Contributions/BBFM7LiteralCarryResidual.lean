import Swarm.Contributions.BBFM7LiteralCarryAdjoint

/-! Deterministic capacity pays the entire omitted coarse suffix by a
single logistic potential. The fine prefix and predecessor are paid
under the same joint law by analytic bounds. These lemmas instantiate
the remaining hcoarse and hres terms, rather than assume them. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralCarryResidual

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open ReferenceVariance OuterReferenceMoments
open DirectedScalarReplay DirectedFiniteDominator FiniteMeanCompletion
open ClippedGeometricLaw SourceDeficitWindow ExcessDecoder
open FiniteCarryResidual SourceDeficitPayment UnboundedSourceDeficit
open LiteralCarryAdjoint

noncomputable section
set_option maxHeartbeats 4000000

def scaleAt (lam : ℝ) (i : ℕ) : ℝ := lam*(2:ℝ)^i

lemma scale_succ (lam : ℝ) (i : ℕ) :
    scaleAt lam (i+1)=2*scaleAt lam i := by
  unfold scaleAt
  rw [pow_succ]
  ring

lemma scale_nonneg (lam : ℝ) (hl : 0≤lam) (i : ℕ) : 0≤scaleAt lam i := by
  unfold scaleAt
  positivity

lemma scale_pos (lam : ℝ) (hl : 0<lam) (i : ℕ) : 0<scaleAt lam i := by
  unfold scaleAt
  positivity

lemma scale_mono (lam : ℝ) (hl : 0≤lam) {i j : ℕ} (h : i≤j) :
    scaleAt lam i≤scaleAt lam j := by
  unfold scaleAt
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h) hl

lemma literal_loss_formula (lam : ℝ) (i : ℕ) :
    lossCoeff lam (Real.exp (-lam)) i=
      2*scaleAt lam i*(p (scaleAt lam i)-p (scaleAt lam (i+1))) := by
  unfold lossCoeff
  rw [levelTilt_exp_neg,ReferenceVariance.D_eq,probability_exp_neg]
  have he : (Real.exp (-(lam*(2:ℝ)^i)))^2=
      Real.exp (-(2*(lam*(2:ℝ)^i))) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  rw [he,probability_exp_neg,scale_succ]
  unfold scaleAt
  ring

/-- Exact logistic backward potential: after cancellation every
intermediate dyadic probability disappears. -/
theorem exact_logistic_adjoint (lam : ℝ) (s n : ℕ) :
    (∑ j ∈ range n,lossCoeff lam (Real.exp (-lam)) (s+j)/(2:ℝ)^j)=
      2*scaleAt lam s*(p (scaleAt lam s)-p (scaleAt lam (s+n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    have he : scaleAt lam (s+n)=scaleAt lam s*(2:ℝ)^n := by
      unfold scaleAt
      rw [pow_add]
      ring
    have hscale : scaleAt lam (s+n)/(2:ℝ)^n=scaleAt lam s := by
      rw [he]
      field_simp
    have hlast : lossCoeff lam (Real.exp (-lam)) (s+n)/(2:ℝ)^n =
        2*scaleAt lam s*(p (scaleAt lam (s+n))-p (scaleAt lam (s+n+1))) := by
      rw [literal_loss_formula]
      calc
        _=2*(scaleAt lam (s+n)/(2:ℝ)^n)*
            (p (scaleAt lam (s+n))-p (scaleAt lam (s+n+1))) := by ring
        _=_ := by rw [hscale]
    rw [hlast,show s+(n+1)=s+n+1 by omega]
    ring

lemma cap_scaled (D m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (l : ℕ → ℕ) (hcap : CapOK D m l) (hi : i<D) :
    scaleAt lam i*(l i:ℝ)≤(m:ℝ)*lam := by
  have hn : l i*2^i≤m :=
    (Nat.mul_le_mul_right _ (hcap i hi)).trans (Nat.div_mul_le_self m (2^i))
  have hr : (l i:ℝ)*(2:ℝ)^i≤(m:ℝ) := by exact_mod_cast hn
  unfold scaleAt
  nlinarith only [mul_le_mul_of_nonneg_left hr hl.le]

/-- No probabilistic tail bound: the actual capacity cancels the
stride in the exact source coefficient. -/
theorem actual_capacity_payment (D m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (l : ℕ → ℕ) (hcap : CapOK D m l) (hi : i<D) :
    lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ)≤
      2*((m:ℝ)*lam)*(p (scaleAt lam i)-p (scaleAt lam (i+1))) := by
  rw [literal_loss_formula]
  have hd : 0≤p (scaleAt lam i)-p (scaleAt lam (i+1)) :=
    sub_nonneg.mpr (p_antitone (scale_mono lam hl.le (by omega)))
  calc
    _= (2*(p (scaleAt lam i)-p (scaleAt lam (i+1))))*
      (scaleAt lam i*(l i:ℝ)) := by ring
    _≤ (2*(p (scaleAt lam i)-p (scaleAt lam (i+1))))*((m:ℝ)*lam) :=
      mul_le_mul_of_nonneg_left (cap_scaled D m i lam hl l hcap hi) (by positivity)
    _=_ := by ring

/-- A finite suffix of arbitrary length is paid by its first logistic
probability, with the nonnegative final probability subtracted. -/
theorem actual_tail_telescope (D m i h : ℕ) (lam : ℝ) (hl : 0<lam)
    (l : ℕ → ℕ) (hcap : CapOK D m l) (hd : i+h≤D) :
    (∑ j ∈ range h,lossCoeff lam (Real.exp (-lam)) (i+j)*(l (i+j):ℝ))≤
      2*((m:ℝ)*lam)*(p (scaleAt lam i)-p (scaleAt lam (i+h))) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hh := ih (by omega)
    have hp := actual_capacity_payment D m (i+h) lam hl l hcap (by omega)
    rw [Finset.sum_range_succ,show i+(h+1)=i+h+1 by omega]
    linarith only [hh,hp]

lemma prob_decay (t : ℝ) : p t≤Real.exp (-t) := by
  unfold p
  rw [Real.exp_neg,inv_eq_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (by linarith)

lemma exp64_upper : Real.exp (-(64:ℝ))≤(3/8:ℝ)^64 := by
  have he : Real.exp (-(64:ℝ))=(Real.exp (-1))^64 := by
    rw [←Real.exp_nat_mul]
    norm_num
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_upper _

theorem actual_tail_64 (D m i h : ℕ) (lam : ℝ) (hl : 0<lam)
    (l : ℕ → ℕ) (hcap : CapOK D m l) (hd : i+h≤D)
    (ht : 64≤scaleAt lam i) (hN : (m:ℝ)*lam≤400) :
    (∑ j ∈ range h,lossCoeff lam (Real.exp (-lam)) (i+j)*(l (i+j):ℝ))≤1/10^8 := by
  have htel := actual_tail_telescope D m i h lam hl l hcap hd
  have hp := (prob_decay (scaleAt lam i)).trans
    ((Real.exp_le_exp.mpr (by linarith : -scaleAt lam i≤ -64)).trans exp64_upper)
  have hN0 : 0≤(m:ℝ)*lam := by positivity
  have hlast := p_nonneg (scaleAt lam (i+h))
  calc
    _≤2*((m:ℝ)*lam)*(p (scaleAt lam i)-p (scaleAt lam (i+h))) := htel
    _≤2*((m:ℝ)*lam)*p (scaleAt lam i) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlast]) (by positivity)
    _≤800*(3/8:ℝ)^64 := by
      have hm := mul_le_mul hN hp (p_nonneg _) (by norm_num : (0:ℝ)≤400)
      nlinarith only [hm]
    _≤_ := by norm_num

/-- The finite table's coarse rows pay their actual source capacity;
the comparison with the rational expression uses exactly one up. -/
theorem actual_row_cap (D m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (l : ℕ → ℕ) (hcap : CapOK D m l) (hi : i<D) (r : Row) (U : ℚ)
    (hU : (m:ℝ)*lam≤(U:ℝ)) (htl : 0<r.tl)
    (ht : (r.tl:ℝ)≤scaleAt lam i)
    (ha : lossCoeff lam (Real.exp (-lam)) i≤(r.ac:ℝ)) :
    lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ)≤(up (r.ac*U/r.tl):ℝ) := by
  have hc := cap_scaled D m i lam hl l hcap hi
  have ht0 : 0<(r.tl:ℝ) := by exact_mod_cast htl
  have hlag : (l i:ℝ)≤(U:ℝ)/(r.tl:ℝ) := by
    apply (le_div_iff₀ ht0).2
    calc
      (l i:ℝ)*(r.tl:ℝ)≤(l i:ℝ)*scaleAt lam i :=
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
      _=scaleAt lam i*(l i:ℝ) := by ring
      _≤_ := hc.trans hU
  have hz := Real.exp_pos (-lam)
  have hz1 : Real.exp (-lam)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha0 := (lossCoeff_nonneg lam _ hl.le hz hz1 i).trans ha
  calc
    _≤(r.ac:ℝ)*(l i:ℝ) := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _≤(r.ac:ℝ)*((U:ℝ)/(r.tl:ℝ)) := mul_le_mul_of_nonneg_left hlag ha0
    _=( (r.ac*U/r.tl:ℚ):ℝ) := by push_cast; ring
    _≤_ := by exact_mod_cast le_up (r.ac*U/r.tl)

lemma remainder_table (a b : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4) :
    remainder (table a b) cut=
      (List.range (19-(cut+13))).map (fun j => row a b (cut+13+j)) := by
  interval_cases cut <;> rfl

/-- All omitted coarse rows in the finite branch, including the
arbitrarily long beyond-table suffix. No hcoarse premise remains. -/
theorem finite_coarse_payment (D m s d : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b U : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hdepth : s+d+(19-(cut+13))≤D)
    (htail : 64≤scaleAt lam (s+d+(19-(cut+13))))
    (hU : (m:ℝ)*lam≤(U:ℝ)) (hU4 : (U:ℝ)≤400)
    (hrow : ∀ j<19-(cut+13),
      0<(row a b (cut+13+j)).tl ∧
      ((row a b (cut+13+j)).tl:ℝ)≤scaleAt lam (s+d+j) ∧
      lossCoeff lam (Real.exp (-lam)) (s+d+j)≤weight a b (cut+13+j))
    (l : ℕ → ℕ) (hcap : CapOK D m l) :
    coarseLoss D s d lam (Real.exp (-lam)) l≤
      (1/10^8:ℝ)+(sumQ ((remainder (table a b) cut).map
        (fun r => up (r.ac*U/r.tl))):ℝ) := by
  let q := 19-(cut+13)
  have hq : s+d+q≤D := hdepth
  have htail' := actual_tail_64 D m (s+d+q) (D-(s+d+q)) lam hl l hcap
    (by omega) htail (hU.trans hU4)
  have hmid : (∑ j ∈ range q,lossCoeff lam (Real.exp (-lam)) (s+d+j)*
      (l (s+d+j):ℝ))≤
      ∑ j ∈ range q,(up ((row a b (cut+13+j)).ac*U/(row a b (cut+13+j)).tl):ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    obtain ⟨hp,ht,ha⟩ := hrow j hj'
    exact actual_row_cap D m (s+d+j) lam hl l hcap (by omega)
      (row a b (cut+13+j)) U hU hp ht ha
  unfold coarseLoss
  rw [show D-(s+d)=q+(D-(s+d+q)) by omega,range_split,
    remainder_table a b cut hcut1 hcut4,List.map_map,sumQ_range]
  dsimp only [Function.comp_apply]
  simpa only [Nat.add_assoc] using
    (show (∑ j ∈ range q,lossCoeff lam (Real.exp (-lam)) (s+d+j)*(l (s+d+j):ℝ))+
        (∑ j ∈ range (D-(s+d+q)),lossCoeff lam (Real.exp (-lam)) (s+d+q+j)*
          (l (s+d+q+j):ℝ)) ≤
        1/10^8+∑ j ∈ range q,(up ((row a b (cut+13+j)).ac*U/
          (row a b (cut+13+j)).tl):ℝ) by linarith only [hmid,htail'])

theorem actual_finite_hdom_from_rows (D m s p d : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b U : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hdepth : s+d+(19-(cut+13))≤D)
    (htail : 64≤scaleAt lam (s+d+(19-(cut+13))))
    (hU : (m:ℝ)*lam≤(U:ℝ)) (hU4 : (U:ℝ)≤400)
    (hrow : ∀ i<d,lossCoeff lam (Real.exp (-lam)) (s+i)≤weight a b (p+i))
    (hcoarseRow : ∀ j<19-(cut+13),
      0<(row a b (cut+13+j)).tl ∧
      ((row a b (cut+13+j)).tl:ℝ)≤scaleAt lam (s+d+j) ∧
      lossCoeff lam (Real.exp (-lam)) (s+d+j)≤weight a b (cut+13+j))
    (l : ℕ → ℕ) (hcap : CapOK D m l) :
    scaledLoss D lam (Real.exp (-lam)) l≤
      score (p+d) (C (terms (table a b) cut U))
        (initial (table a b) cut U:ℝ) (windowExcess m s p d l)+
      fineResidual a b cut s lam (Real.exp (-lam)) l := by
  exact actual_finite_hdom D m s p d lam _ a b U cut hcut1 hcut4 hsp hlen
    (by omega) hrow l (finite_coarse_payment D m s d lam hl a b U cut hcut1 hcut4
      hdepth htail hU hU4 hcoarseRow l hcap)

/-- Opposite secant inequality to the one in ReferenceVariance.
The global derivative magnitude is at most one quarter. -/
lemma logistic_upper {x y : ℝ} (hxy : x≤y) :
    p x-p y≤(y-x)/4 := by
  rcases eq_or_lt_of_le hxy with he | hh
  · subst y; simp
  have hc : Continuous p := by
    unfold p
    exact continuous_const.div (continuous_const.add Real.continuous_exp)
      (fun _ => by positivity)
  obtain ⟨c,_,he⟩ := exists_hasDerivAt_eq_slope p (fun x => -v x)
    hh hc.continuousOn (fun x _ => p_deriv x)
  have he' := (eq_div_iff (sub_ne_zero.mpr hh.ne')).mp he
  have hp := mul_le_mul_of_nonneg_right (v_le_quarter c) (sub_nonneg.mpr hxy)
  nlinarith only [he',hp]

lemma fine_coeff_le (lam : ℝ) (hl : 0≤lam) (i : ℕ) :
    lossCoeff lam (Real.exp (-lam)) i≤(scaleAt lam i)^2/2 := by
  rw [literal_loss_formula,scale_succ]
  have ht := scale_nonneg lam hl i
  have hh := logistic_upper (show scaleAt lam i≤2*scaleAt lam i by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤2*scaleAt lam i by positivity)]

lemma fine_square_sum (lam : ℝ) (s : ℕ) :
    (∑ i ∈ range s,(scaleAt lam i)^2)=((scaleAt lam s)^2-lam^2)/3 := by
  induction s with
  | zero => simp [scaleAt]
  | succ s ih =>
    rw [Finset.sum_range_succ,ih,scale_succ]
    ring

lemma actual_fine_coeff_sum (lam : ℝ) (hl : 0≤lam) (s : ℕ)
    (hs : s=0 ∨ scaleAt lam s≤1/4096) :
    (∑ i ∈ range s,lossCoeff lam (Real.exp (-lam)) i)≤1/(6*(4096:ℝ)^2) := by
  rcases hs with rfl | hs
  · norm_num
  have h := Finset.sum_le_sum (s:=range s) (fun i _ => fine_coeff_le lam hl i)
  rw [←Finset.sum_div,fine_square_sum] at h
  have ht := scale_nonneg lam hl s
  have hs2 := pow_le_pow_left₀ ht hs 2
  nlinarith only [h,hs2,sq_nonneg lam]

lemma fine_prob_lower (lam : ℝ) (hl : 0≤lam) (i : ℕ)
    (ht : scaleAt lam i≤1/4096) :
    (1/3:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))) := by
  change (1/3:ℝ)≤RetainedFourier.GoodPath.probability (levelTilt i (Real.exp (-lam)))
  rw [levelTilt_exp_neg,ReferenceVariance.D_eq,probability_exp_neg]
  change (1/3:ℝ)≤p (scaleAt lam i)
  have hp := logistic_upper (scale_nonneg lam hl i)
  have hp0 : p 0=1/2 := by norm_num [p]
  rw [hp0] at hp
  linarith only [hp,ht]

lemma predecessor_norm (D m s : ℕ) (lam : ℝ) (hl : 0<lam)
    (hsD : s≤D) (hs : s=0 ∨ scaleAt lam s≤1/4096) :
    actualNorm D m (Real.exp (-lam)) (predecessor s)≤8 := by
  cases s with
  | zero =>
    unfold actualNorm
    have hp0 : predecessor 0=(fun _ : ℕ → ℕ => (0:ℝ)) := by
      funext l
      simp [predecessor]
    rw [hp0]
    simp only [zero_pow (by norm_num : 2≠0)]
    rw [joint_const D m m 0 le_rfl _ (Real.exp_pos _).le 0,Real.sqrt_zero]
    norm_num
  | succ s =>
    have hs' : scaleAt lam (s+1)≤1/4096 := hs.resolve_left (by omega)
    have ht := (scale_mono lam hl.le (Nat.le_succ s)).trans hs'
    have hh := actual_fine_lag_norm D m s (Real.exp (-lam)) (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by linarith)) (by omega) (fine_prob_lower lam hl.le s ht)
    change actualNorm D m (Real.exp (-lam)) (fun l => (l s:ℝ))≤8
    exact hh

/-- Analytic fine payment of the unchanged normalized checker.
No fine coefficient sum or preceding-lag norm is a hypothesis. -/
theorem actual_fine_residual_payment (D m s : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hsD : s≤D) (hs : s=0 ∨ scaleAt lam s≤1/4096) :
    actualNorm D m (Real.exp (-lam))
        (fineResidual a b cut s lam (Real.exp (-lam)))≤(finePay (table a b) cut:ℝ) := by
  let z := Real.exp (-lam)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0≤prevWeight a b cut := by
    rw [prevWeight_eq a b cut hcut1 hcut4]
    exact div_nonneg (adj_nonneg _ _ _ (weight_nonneg a b)) (by norm_num)
  have hp (i : ℕ) (hi : i∈range s) : (1/3:ℝ)≤SmallTilt.prob (levelTilt i z) := by
    have hi' := Finset.mem_range.mp hi
    have hs' : scaleAt lam s≤1/4096 := hs.resolve_left (by omega)
    exact fine_prob_lower lam hl.le i ((scale_mono lam hl.le hi'.le).trans hs')
  exact actual_finePay_budget D m z hz hz1 (table a b) cut (range s)
    (lossCoeff lam z) (fun i hi => by have h := Finset.mem_range.mp hi; omega)
    hp (fun i _ => lossCoeff_nonneg lam z hl.le hz hz1 i)
    (actual_fine_coeff_sum lam hl.le s hs) (predecessor s)
    (predecessor_norm D m s lam hl hsD hs) (prevWeight a b cut) hc rfl

/-- Upper-rounding error is less than one grid unit, with the same
rounding primitive used by the executable checker. -/
lemma up_le_grid (x : ℚ) : up x≤x+1/(grid:ℚ) := by
  have hg : 0<(grid:ℚ) := by norm_num [grid]
  have hf : (-x)*(grid:ℚ)<
      ((⌊(-x)*(grid:ℚ)⌋:ℤ):ℚ)+1 := Int.lt_floor_add_one _
  calc
    up x= -((⌊(-x)*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ) := by
      unfold up down
      ring
    _≤x+1/(grid:ℚ) := by
      apply (div_le_iff₀ hg).2
      have he : (x+1/(grid:ℚ))*(grid:ℚ)=x*(grid:ℚ)+1 := by
        field_simp [ne_of_gt hg]
      rw [he]
      linarith only [hf]

/-- The last argument of the min in row.ac is precisely tu/4.
It gives a uniform analytic carry bound without evaluating expBox. -/
lemma row_ac_upper (a b : ℚ) (j : ℕ) (hb0 : 0≤b) (hb1 : b≤1) :
    weight a b j≤((2:ℝ)^j/4096)^2/2+1/10^20 := by
  let w : ℚ := (2:ℚ)^j/4096
  let tu : ℚ := b*w
  have hw : 0≤w := by dsimp [w]; positivity
  have ht0 : 0≤tu := mul_nonneg hb0 hw
  have htw : tu≤w := by
    simpa [tu] using mul_le_mul_of_nonneg_right hb1 hw
  have hrow : (row a b j).ac≤tu^2/2+1/(grid:ℚ) := by
    unfold row
    dsimp only
    apply max_le
    · change 0≤tu^2/2+1/(grid:ℚ)
      positivity
    · refine (up_le_grid _).trans ?_
      apply add_le_add_left
      calc
        _≤2*tu*(tu/4) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _=tu^2/2 := by ring
  have hs : tu^2≤w^2 := pow_le_pow_left₀ ht0 htw 2
  have hq : (row a b j).ac≤w^2/2+1/(grid:ℚ) := by
    linarith only [hrow,hs]
  unfold weight
  have hh : ((row a b j).ac:ℝ)≤((w^2/2+1/(grid:ℚ)):ℝ) := by exact_mod_cast hq
  have hg20 : ((1/(grid:ℚ)):ℝ)=1/(10^20:ℝ) := by norm_num [grid]
  rw [hg20] at hh
  simpa [w] using hh

theorem prevWeight_uniform (a b : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hb0 : 0≤b) (hb1 : b≤1) :
    prevWeight a b cut≤1/512+1/10^20 := by
  unfold prevWeight
  rw [selected_table a b cut hcut1 hcut4,List.map_map,sumQ_range]
  simp only [Function.comp_apply,row_index]
  calc
    _≤∑ j ∈ range (cut+13),(((2:ℝ)^j/4096)^2/2+1/10^20)/(2:ℝ)^(j+1) := by
      apply Finset.sum_le_sum
      intro j _
      push_cast
      exact div_le_div_of_nonneg_right (row_ac_upper a b j hb0 hb1) (by positivity)
    _≤_ := by
      interval_cases cut <;> norm_num [Finset.sum_range_succ]

/-- The literal finite residual is below 1/40 for every pivot box
with 0 <= b <= 1. No accepted-cell premise or floating-point check. -/
theorem actual_finite_residual_payment (D m s : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hb0 : 0≤b) (hb1 : b≤1)
    (hsD : s≤D) (hs : s=0 ∨ scaleAt lam s≤1/4096) :
    actualNorm D m (Real.exp (-lam))
      (fineResidual a b cut s lam (Real.exp (-lam)))≤1/40 := by
  have hh := actual_fine_residual_payment D m s lam hl a b cut hcut1 hcut4 hsD hs
  have hp := prevWeight_uniform a b cut hcut1 hcut4 hb0 hb1
  have hf : (finePay (table a b) cut:ℝ)≤1/40 := by
    unfold finePay
    push_cast
    change (4/(3*(4096:ℝ)^2))+8*prevWeight a b cut≤1/40
    linarith only [hp]
  exact hh.trans hf

lemma fineResidual_nonneg (a b : ℚ) (cut s : ℕ) (lam : ℝ) (hl : 0<lam)
    (hcut1 : 1≤cut) (hcut4 : cut≤4) (l : ℕ → ℕ) :
    0≤fineResidual a b cut s lam (Real.exp (-lam)) l := by
  have hz := Real.exp_pos (-lam)
  have hz1 : Real.exp (-lam)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0≤prevWeight a b cut := by
    rw [prevWeight_eq a b cut hcut1 hcut4]
    exact div_nonneg (adj_nonneg _ _ _ (weight_nonneg a b)) (by norm_num)
  unfold fineResidual fineLoss
  exact add_nonneg (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (lossCoeff_nonneg lam _ hl.le hz hz1 i) (Nat.cast_nonneg _)))
    (mul_nonneg hc (predecessor_nonneg s l))

/-- The actual finite comparison endpoint with both hdom and hres
removed. Only deterministic table interval/index witnesses remain,
to be provided by the row_sound and pivot-depth work of #428. -/
theorem actual_finite_dominator_with_carry (D m s p d : ℕ) (lam : ℝ)
    (hl : 0<lam) (a b N U : ℚ) (cut : ℕ)
    (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (ha0 : 0<a) (hb0 : 0≤b) (hb1 : b≤1)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hdepth : s+d+(19-(cut+13))≤D)
    (hs : s=0 ∨ scaleAt lam s≤1/4096)
    (htail : 64≤scaleAt lam (s+d+(19-(cut+13))))
    (hU : (m:ℝ)*lam≤(U:ℝ)) (hU4 : (U:ℝ)≤400)
    (hr : ∀ r∈selected (table a b) cut,0≤r.rho ∧ r.rho<1)
    (hK : ∀ i<d,levelRow (s+i) m≤K (terms (table a b) cut U) (p+i))
    (hR : ∀ i<d,rho (levelTilt (s+i) (Real.exp (-lam)))≤
      R (terms (table a b) cut U) (p+i))
    (hrow : ∀ i<d,lossCoeff lam (Real.exp (-lam)) (s+i)≤weight a b (p+i))
    (hcoarseRow : ∀ j<19-(cut+13),
      0<(row a b (cut+13+j)).tl ∧
      ((row a b (cut+13+j)).tl:ℝ)≤scaleAt lam (s+d+j) ∧
      lossCoeff lam (Real.exp (-lam)) (s+d+j)≤weight a b (cut+13+j)) :
    let z := Real.exp (-lam)
    let q := dominator (table a b) N cut 4 (some U)
    actualNorm D m z (fun l => lam*meanLoss D z l-4)≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))≤(q.2.2:ℝ) := by
  let z := Real.exp (-lam)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hU0 : 0≤U := by
    exact_mod_cast (show (0:ℝ)≤(U:ℝ) from (by positivity : 0≤(m:ℝ)*lam).trans hU)
  have ha : ∀ r∈table a b,0≤r.ac := by
    intro r h
    rcases List.mem_map.mp h with ⟨j,_,rfl⟩
    have hw := weight_nonneg a b j
    dsimp [weight] at hw
    exact_mod_cast hw
  have ht : ∀ r∈table a b,0<r.tl := by
    intro r h
    rcases List.mem_map.mp h with ⟨j,_,rfl⟩
    change 0<a*((2:ℚ)^j/4096)
    positivity
  have hlen' : p+d=(terms (table a b) cut U).length := by
    unfold terms
    rw [List.length_map,selected_table a b cut hcut1 hcut4,List.length_map,List.length_range,hlen]
  exact actual_finite_dominator_budget D m s p d lam z hl.le hz hz1
    (by omega) (table a b) N U cut hU0 ha ht hr hlen' hK hR
    (fineResidual a b cut s lam z)
    (fineResidual_nonneg a b cut s lam hl hcut1 hcut4)
    (fun l hcap => actual_finite_hdom_from_rows D m s p d lam hl a b U cut
      hcut1 hcut4 hsp hlen hdepth htail hU hU4 hrow hcoarseRow l hcap)
    (actual_finite_residual_payment D m s lam hl a b cut hcut1 hcut4 hb0 hb1
      (by omega) hs)

#print axioms actual_finite_residual_payment
#print axioms actual_finite_dominator_with_carry

#print axioms exact_logistic_adjoint
#print axioms actual_tail_telescope
#print axioms actual_finite_hdom_from_rows
#print axioms actual_fine_residual_payment

end
end Swarm.BBFM7.LiteralCarryResidual
