import Swarm.Contributions.BBFM7AdjointCarryTransport

/-! Deterministic fine and coarse payments for the literal source.
The finite coarse suffix is bounded by a logistic telescope, not a
sum of separately estimated moments or a numerical infinite tail. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.AdjointCarryTransport

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments ReferenceVariance
open OuterDependentMoments RetainedFourier.GoodPath
open ExcessDecoder FiniteCarryResidual SourceDeficitWindow SourceDeficitPayment
open DirectedScalarReplay DirectedFiniteDominator
open ClippedGeometricLaw FiniteMeanCompletion
open UnboundedSourceDeficit UnboundedCoarseTable

noncomputable section
set_option maxHeartbeats 8000000

lemma logistic_drop_quarter (t : ℝ) (ht : 0≤t) :
    p t-p (2*t)≤t/4 := by
  rcases eq_or_lt_of_le ht with he|hp
  · rw [← he]; norm_num
  have hc : Continuous p := by
    unfold p
    exact continuous_const.div (continuous_const.add Real.continuous_exp)
      (fun x => (add_pos zero_lt_one (Real.exp_pos x)).ne')
  have hlt : t<2*t := by linarith
  obtain ⟨c,_,hs⟩ := exists_hasDerivAt_eq_slope p (fun x => -v x)
    hlt hc.continuousOn (fun x _ => p_deriv x)
  have hh := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs
  have h := mul_le_mul_of_nonneg_left (v_le_quarter c) ht
  nlinarith only [hh,h]

lemma literal_lossCoeff_fine (lam : ℝ) (hl : 0≤lam) (i : ℕ) :
    lossCoeff lam (Real.exp (-lam)) i≤(lam*(2:ℝ)^i)^2/2 := by
  let t := lam*(2:ℝ)^i
  have ht : 0≤t := by dsimp [t]; positivity
  rw [literal_lossCoeff,pow_succ]
  change 2*t*(p t-p (lam*((2:ℝ)^i*2)))≤t^2/2
  rw [show lam*((2:ℝ)^i*2)=2*t by dsimp [t]; ring]
  have h := mul_le_mul_of_nonneg_left (logistic_drop_quarter t ht)
    (show 0≤2*t by positivity)
  nlinarith only [h]

lemma fine_sq_sum (lam : ℝ) (s : ℕ) :
    (∑ i∈range s,(lam*(2:ℝ)^i)^2)=
      ((lam*(2:ℝ)^s)^2-lam^2)/3 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    ring

lemma fine_probability (lam : ℝ) (i : ℕ) (ht : lam*(2:ℝ)^i≤1/4096) :
    (1/3:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))) := by
  change (1/3:ℝ)≤probability (levelTilt i (Real.exp (-lam)))
  rw [levelTilt_exp_neg,D_eq]
  unfold probability
  apply (le_div_iff₀ (by positivity)).2
  have h := Real.add_one_le_exp (-(lam*(2:ℝ)^i))
  linarith only [ht,h]

lemma fine_prefix_coeff (lam : ℝ) (hl : 0≤lam) (s : ℕ)
    (hs : s=0 ∨ lam*(2:ℝ)^s≤1/4096) :
    (∑ i∈range s,lossCoeff lam (Real.exp (-lam)) i)≤1/(6*(4096:ℝ)^2) := by
  rcases hs with rfl|hs
  · simp
  calc
    _≤∑ i∈range s,(lam*(2:ℝ)^i)^2/2 :=
      Finset.sum_le_sum (fun i _ => literal_lossCoeff_fine lam hl i)
    _=((lam*(2:ℝ)^s)^2-lam^2)/6 := by
      rw [← Finset.sum_div,fine_sq_sum]; ring
    _≤_ := by
      have h := pow_le_pow_left₀ (show 0≤lam*(2:ℝ)^s by positivity) hs 2
      nlinarith only [h,sq_nonneg lam]

lemma fine_prefix_prob (lam : ℝ) (hl : 0≤lam) (s i : ℕ)
    (hs : s=0 ∨ lam*(2:ℝ)^s≤1/4096) (hi : i<s) :
    (1/3:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))) := by
  rcases hs with hs|hs
  · omega
  apply fine_probability
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi.le) hl).trans hs

lemma predecessor_norm (D m s : ℕ) (lam : ℝ) (hl : 0<lam) (hd : s≤D)
    (hs : s=0 ∨ lam*(2:ℝ)^s≤1/4096) :
    actualNorm D m (Real.exp (-lam)) (predecessor s)≤8 := by
  by_cases h : s=0
  · subst s
    unfold actualNorm predecessor
    simp only [ite_true,zero_pow (by norm_num : 2≠0)]
    rw [joint_const D m m 0 le_rfl _ (Real.exp_pos _).le 0,Real.sqrt_zero]
    norm_num
  · have hpred : predecessor s = fun l => (l (s-1):ℝ) :=
      funext (fun l => by simp only [predecessor, h, ↓reduceIte])
    rw [hpred]
    exact actual_fine_lag_norm D m (s-1) (Real.exp (-lam)) (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by linarith)) (by omega)
      (fine_prefix_prob lam hl.le s (s-1) hs (by omega))

lemma up_le_step (x : ℚ) : up x≤x+1/(10:ℚ)^20 := by
  have hg : (0 : ℚ) < (grid : ℚ) := by norm_num [grid]
  have h : -x * (grid : ℚ) < (⌊-x * (grid : ℚ)⌋ : ℚ) + 1 := Int.lt_floor_add_one (-x * (grid : ℚ))
  have hdiv : (-x * (grid : ℚ)) / (grid : ℚ) < ((⌊-x * (grid : ℚ)⌋ : ℚ) + 1) / (grid : ℚ) :=
    div_lt_div_of_pos_right h hg
  rw [mul_div_cancel_right₀ (-x) hg.ne', add_div] at hdiv
  have hg_eq : (grid : ℚ) = (10 : ℚ) ^ 20 := by norm_num [grid]
  unfold up down
  rw [hg_eq] at hdiv ⊢
  linarith only [hdiv]

lemma row_ac_fine_upper (a b : ℚ) (j : ℕ) (hb : 0≤b) (hb' : b≤1) :
    weight a b j≤((2:ℝ)^j/4096)^2/2+1/10^20 := by
  let tu : ℚ := b*((2:ℚ)^j/4096)
  have ht : 0≤tu := by dsimp [tu]; positivity
  have ht' : (tu:ℝ)≤(2:ℝ)^j/4096 := by
    dsimp [tu]
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hb')
  have H (x : ℚ) :
      (up (2*tu*min x (tu/4)):ℝ)≤((2:ℝ)^j/4096)^2/2+1/10^20 := by
    have h1 := up_le_step (2*tu*min x (tu/4))
    have h2 : 2*tu*min x (tu/4)≤tu^2/2 := by
      have hh := mul_le_mul_of_nonneg_left (min_le_right x (tu/4))
        (show 0≤2*tu by positivity)
      nlinarith only [hh]
    have h3q : up (2*tu*min x (tu/4)) ≤ tu^2/2 + 1/(10:ℚ)^20 := by linarith only [h1, h2]
    have h3 : (up (2*tu*min x (tu/4)):ℝ) ≤ ((tu^2/2 + 1/(10:ℚ)^20 : ℚ) : ℝ) := by
      exact_mod_cast h3q
    push_cast at h3
    have h4 := pow_le_pow_left₀ (show (0:ℝ)≤tu by exact_mod_cast ht) ht' 2
    linarith only [h3,h4]
  unfold weight
  change ((max 0 (up (2*tu*min _ (tu/4))):ℚ):ℝ)≤_
  push_cast [Rat.cast_max]
  exact max_le (by positivity) (H _)

lemma carryCoeff_finite (a b : ℚ) (cut : ℕ) (hc : 1≤cut) (hc' : cut≤4)
    (hb : 0≤b) (hb' : b≤1) :
    carryCoeff a b cut≤1/512+1/10^20 := by
  unfold carryCoeff
  rw [← table_predecessor a b cut hc hc',adj_sum,Finset.sum_div]
  simp only [Nat.zero_add]
  calc
    _≤∑ j∈range (cut+13),(((2:ℝ)^j/4096)^2/2+1/10^20)/(2:ℝ)^j/2 := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (row_ac_fine_upper a b j hb hb') (by positivity))
        (by norm_num)
    _≤_ := by interval_cases cut <;> norm_num [Finset.sum_range_succ]

/-- The actual fine residual pays both the finite and none branches.
The only scale requirement is the real pivot cut; no presumed moment
bound, supplied geometric sum or prior carry coefficient guard. -/
theorem actual_fine_residual (D m s cut : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b : ℚ) (hc : 1≤cut) (hc' : cut≤4) (hb : 0≤b) (hb' : b≤1)
    (hd : s≤D) (hs : s=0 ∨ lam*(2:ℝ)^s≤1/4096) :
    actualNorm D m (Real.exp (-lam)) (actualFine s cut lam (Real.exp (-lam)) a b)≤1/40 ∧
    actualNorm D m (Real.exp (-lam)) (actualFine s cut lam (Real.exp (-lam)) a b)≤
      (finePay (table a b) cut:ℝ) := by
  let z := Real.exp (-lam)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hidx (i : ℕ) (hi : i∈range s) : i<D := by
    have := Finset.mem_range.mp hi
    omega
  have hp (i : ℕ) (hi : i∈range s) :
      (1/3:ℝ)≤SmallTilt.prob (levelTilt i z) :=
    fine_prefix_prob lam hl.le s i hs (Finset.mem_range.mp hi)
  have ha (i : ℕ) (_ : i∈range s) : 0≤lossCoeff lam z i :=
    lossCoeff_nonneg lam z hl.le hz hz1 i
  have hsum := fine_prefix_coeff lam hl.le s hs
  have hP := predecessor_norm D m s lam hl hd hs
  have hc0 := carryCoeff_nonneg a b cut hc hc'
  have hcb := carryCoeff_finite a b cut hc hc' hb hb'
  constructor
  · exact finite_residual_norm D m z hz hz1 (range s) (lossCoeff lam z)
      hidx hp ha hsum (predecessor s) hP (carryCoeff a b cut) hc0 hcb
  · exact actual_finePay_budget D m z hz hz1 (table a b) cut (range s)
      (lossCoeff lam z) hidx hp ha hsum (predecessor s) hP
      (carryCoeff a b cut) hc0 rfl

lemma logistic_drop_sum (f : ℕ → ℝ) (s d : ℕ) :
    (∑ i∈range d, (f (s+i)-f (s+i+1)))=f s-f (s+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, show s + (d + 1) = s + d + 1 by omega]
    ring

lemma path_capacity (D m i : ℕ) (lam : ℝ) (hl : 0<lam) (hi : i<D)
    (l : ℕ → ℕ) (hcap : CapOK D m l) :
    (l i:ℝ)*(lam*(2:ℝ)^i)≤(m:ℝ)*lam := by
  have hn : l i*2^i≤m :=
    (Nat.mul_le_mul_right _ (hcap i hi)).trans (Nat.div_mul_le_self m (2^i))
  have hR : (l i:ℝ)*(2:ℝ)^i≤(m:ℝ) := by exact_mod_cast hn
  nlinarith only [mul_le_mul_of_nonneg_left hR hl.le]

lemma path_loss_telescope_term (D m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (hi : i<D) (l : ℕ → ℕ) (hcap : CapOK D m l) :
    lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ)≤
      2*((m:ℝ)*lam)*(p (lam*(2:ℝ)^i)-p (lam*(2:ℝ)^(i+1))) := by
  rw [literal_lossCoeff]
  have ht : lam*(2:ℝ)^i≤lam*(2:ℝ)^(i+1) := by
    rw [pow_succ]
    nlinarith only [show 0≤lam*(2:ℝ)^i by positivity]
  have hd := sub_nonneg.mpr (p_antitone ht)
  have h := mul_le_mul_of_nonneg_right (path_capacity D m i lam hl hi l hcap) hd
  nlinarith only [h]

/-- A sharp finite telescope on the actual supported source. No
number-of-levels estimate or high-scale marginal moment is used. -/
theorem actual_suffix_logistic_bound (D m s h : ℕ) (lam : ℝ) (hl : 0<lam)
    (hD : s+h≤D) (l : ℕ → ℕ) (hcap : CapOK D m l) :
    (∑ j∈range h,lossCoeff lam (Real.exp (-lam)) (s+j)*(l (s+j):ℝ))≤
      2*((m:ℝ)*lam)*(p (lam*(2:ℝ)^s)-p (lam*(2:ℝ)^(s+h))) := by
  calc
    _≤∑ j∈range h,2*((m:ℝ)*lam)*
      (p (lam*(2:ℝ)^(s+j))-p (lam*(2:ℝ)^(s+j+1))) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact path_loss_telescope_term D m (s+j) lam hl (by omega) l hcap
    _=_ := by
      rw [← Finset.mul_sum,logistic_drop_sum (fun i => p (lam*(2:ℝ)^i))]

lemma p_le_exp (t : ℝ) : p t≤Real.exp (-t) := by
  rw [← probability_exp_neg]
  unfold probability
  exact div_le_self (Real.exp_pos _).le (by linarith only [Real.exp_pos (-t)])

lemma exp_neg64_le : Real.exp (-64)≤(1/2:ℝ)^64 := by
  have h1 : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)])
  have h64 : (Real.exp (-1))^64 ≤ (1/2:ℝ)^64 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 64
  rw [← Real.exp_nat_mul] at h64
  have he : ((64:ℕ):ℝ) * (-1) = (-64:ℝ) := by norm_num
  rwa [he] at h64

/-- The finite band's entire beyond-table tail, strictly within the
literal 10^-8 constant. This is true for arbitrary finite depth. -/
theorem finite_omitted_high (D m s h : ℕ) (lam : ℝ) (hl : 0<lam)
    (hD : s+h≤D) (hN : (m:ℝ)*lam≤400) (ht : 64≤lam*(2:ℝ)^s)
    (l : ℕ → ℕ) (hcap : CapOK D m l) :
    (∑ j∈range h,lossCoeff lam (Real.exp (-lam)) (s+j)*(l (s+j):ℝ))≤1/10^8 := by
  have hbound := actual_suffix_logistic_bound D m s h lam hl hD l hcap
  have hp : p (lam*(2:ℝ)^s)≤(1/2:ℝ)^64 :=
    (p_le_exp _).trans ((Real.exp_le_exp.mpr (by linarith only [ht])).trans exp_neg64_le)
  have hdrop : p (lam*(2:ℝ)^s)-p (lam*(2:ℝ)^(s+h))≤(1/2:ℝ)^64 := by
    linarith only [hp,p_nonneg (lam*(2:ℝ)^(s+h))]
  have hm := mul_le_mul_of_nonneg_left hdrop (show 0≤2*((m:ℝ)*lam) by positivity)
  have hm' := mul_le_mul_of_nonneg_right hN (show 0≤2*(1/2:ℝ)^64 by positivity)
  have hsmall : (1/2:ℝ)^64 ≤ 1/10^12 := by
    have h10 : (1/2:ℝ)^10 ≤ 1/1000 := by norm_num
    have h40 : ((1/2:ℝ)^10)^4 ≤ (1/1000:ℝ)^4 := pow_le_pow_left₀ (by positivity) h10 4
    have hle : (1/2:ℝ)^64 ≤ (1/2:ℝ)^40 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have heq : ((1/2:ℝ)^10)^4 = (1/2:ℝ)^40 := by rw [← pow_mul]
    rw [heq] at h40
    have hnum : (1/1000:ℝ)^4 = 1/10^12 := by norm_num
    linarith only [hle, h40, hnum]
  have hfin : 400 * (2 * (1/2:ℝ)^64) ≤ 1/10^8 := by
    have := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (800:ℝ) by norm_num)
    linarith only [this]
  linarith only [hbound, hm, hm', hfin]

lemma remainder_exact (a b : ℚ) (cut : ℕ) (hc : 1≤cut) (hc' : cut≤4) :
    remainder (table a b) cut=
      (List.range (6-cut)).map (fun j => row a b (cut+13+j)) := by
  interval_cases cut <;> rfl

lemma list_sum_range (f : ℕ→ℝ) (n : ℕ) :
    ((List.range n).map f).sum=∑ i∈range n,f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]
    simp

def physical (pivot : ℕ) (r : Row) : ℕ := pivot+r.j-12

/-- No gaps or duplicate levels at either edge of the selected table. -/
theorem actual_coarse_partition (D s d cut pivot : ℕ) (lam z : ℝ)
    (a b : ℚ) (l : ℕ→ℕ) (hc : 1≤cut) (hc' : cut≤4)
    (hstart : s+d=pivot+cut+1) (hD : pivot+7≤D) :
    actualCoarse D s d lam z l=
      ((remainder (table a b) cut).map (fun r =>
        lossCoeff lam z (physical pivot r)*(l (physical pivot r):ℝ))).sum+
      ∑ j∈range (D-(pivot+7)),lossCoeff lam z (pivot+7+j)*(l (pivot+7+j):ℝ) := by
  unfold actualCoarse
  rw [hstart]
  rw [show D-(pivot+cut+1)=(6-cut)+(D-(pivot+7)) by omega,split_sum]
  rw [remainder_exact a b cut hc hc']
  simp only [List.map_map]
  rw [list_sum_range]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, physical, row_index]
    rw [show pivot+(cut+13+i)-12=pivot+cut+1+i by omega]
  · apply Finset.sum_congr rfl
    intro i _
    rw [show pivot+cut+1+(6-cut+i)=pivot+7+i by omega]

lemma row_sum_le (rs : List Row) (f : Row→ℝ) (g : Row→ℚ)
    (h : ∀ r∈rs, f r≤(g r:ℝ)) :
    (rs.map f).sum≤(sumQ (rs.map g):ℝ) := by
  induction rs with
  | nil => simp [sumQ]
  | cons r rs ih =>
    rw [sumQ_eq_sum]
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    exact add_le_add (h r (by simp))
      (by simpa [sumQ_eq_sum] using ih (fun v hv => h v (by simp [hv])))

theorem finite_table_coarse (D m pivot cut : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b U : ℚ) (hN : (m:ℝ)*lam≤(U:ℝ))
    (l : ℕ→ℕ) (hcap : CapOK D m l)
    (hrow : ∀ r∈remainder (table a b) cut, physical pivot r<D ∧
      0<r.tl ∧ (r.tl:ℝ)≤lam*(2:ℝ)^(physical pivot r) ∧
      lossCoeff lam (Real.exp (-lam)) (physical pivot r)≤(r.ac:ℝ)) :
    ((remainder (table a b) cut).map (fun r =>
      lossCoeff lam (Real.exp (-lam)) (physical pivot r)*(l (physical pivot r):ℝ))).sum≤
      (sumQ ((remainder (table a b) cut).map (fun r => up (r.ac*U/r.tl))):ℝ) := by
  apply row_sum_le
  intro r hr
  obtain ⟨hi,htl,ht,hac⟩ := hrow r hr
  have htlR : 0<(r.tl:ℝ) := by exact_mod_cast htl
  have hcap' := path_capacity D m (physical pivot r) lam hl hi l hcap
  have hL : (l (physical pivot r):ℝ)≤(U:ℝ)/(r.tl:ℝ) := by
    apply (le_div_iff₀ htlR).2
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (hcap'.trans hN)
  have h0 : 0≤(r.ac:ℝ) :=
    (lossCoeff_nonneg lam (Real.exp (-lam)) hl.le (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by linarith)) _).trans hac
  calc
    _≤(r.ac:ℝ)*((U:ℝ)/(r.tl:ℝ)) :=
      mul_le_mul hac hL (Nat.cast_nonneg _) h0
    _≤_ := by
      have hu : ((r.ac*U/r.tl:ℚ):ℝ)≤(up (r.ac*U/r.tl):ℝ) := by exact_mod_cast le_up _
      push_cast at hu
      convert hu using 1; ring

/-- The exact hcoarse premise in actual_finite_hdom, with no source
coarse assumption: floor capacity plus the logistic suffix telescope. -/
theorem actual_finite_coarse_payment (D m s d cut pivot : ℕ)
    (lam : ℝ) (hl : 0<lam) (a b U : ℚ) (hc : 1≤cut) (hc' : cut≤4)
    (hstart : s+d=pivot+cut+1) (hD : pivot+7≤D)
    (hN : (m:ℝ)*lam≤(U:ℝ)) (hU : U≤400)
    (htail : 64≤lam*(2:ℝ)^(pivot+7))
    (l : ℕ→ℕ) (hcap : CapOK D m l)
    (hrow : ∀ r∈remainder (table a b) cut, physical pivot r<D ∧
      0<r.tl ∧ (r.tl:ℝ)≤lam*(2:ℝ)^(physical pivot r) ∧
      lossCoeff lam (Real.exp (-lam)) (physical pivot r)≤(r.ac:ℝ)) :
    actualCoarse D s d lam (Real.exp (-lam)) l≤(1/10^8:ℝ)+
      (sumQ ((remainder (table a b) cut).map (fun r => up (r.ac*U/r.tl))):ℝ) := by
  rw [actual_coarse_partition D s d cut pivot lam (Real.exp (-lam)) a b l hc hc' hstart hD]
  have h1 := finite_table_coarse D m pivot cut lam hl a b U hN l hcap hrow
  have h2 := finite_omitted_high D m (pivot+7) (D-(pivot+7)) lam hl
    (by omega) (hN.trans (by exact_mod_cast hU)) htail l hcap
  linarith only [h1,h2]

/-- Exact actual none-branch coarse payment using the same joint law. -/
theorem actual_none_coarse_payment (D m s d cut pivot : ℕ)
    (lam : ℝ) (hl : 0<lam) (hm : 0<m) (a b N : ℚ)
    (hc : 1≤cut) (hc' : cut≤4) (hstart : s+d=pivot+cut+1)
    (hD : pivot+7≤D) (htail : 64≤lam*(2:ℝ)^(pivot+7))
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam))
    (first : Bool)
    (hrow : ∀ r∈remainder (table a b) cut, physical pivot r<D ∧ 0<r.tl ∧
      (r.tl:ℝ)≤lam*(2:ℝ)^(physical pivot r) ∧
      lam*(2:ℝ)^(physical pivot r)≤(r.tu:ℝ) ∧
      (r.pl:ℝ)≤SmallTilt.prob (levelTilt (physical pivot r) (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) (physical pivot r)≤(r.ac:ℝ)) :
    lossMoment D m (Real.exp (-lam)) first (actualCoarse D s d lam (Real.exp (-lam))) /
      Real.sqrt ((m:ℝ)*lam)≤(highPay (table a b) N cut first:ℝ) := by
  have he := funext (fun l => actual_coarse_partition D s d cut pivot lam
    (Real.exp (-lam)) a b l hc hc' hstart hD)
  rw [he]
  exact actual_highPay_budget D m (pivot+7) (D-(pivot+7)) cut lam hl hm
    (table a b) (physical pivot) N first hrt hroot (by omega) htail hrow

#print axioms actual_suffix_logistic_bound
#print axioms actual_fine_residual
#print axioms actual_finite_coarse_payment
#print axioms actual_none_coarse_payment

end
end Swarm.BBFM7.AdjointCarryTransport
