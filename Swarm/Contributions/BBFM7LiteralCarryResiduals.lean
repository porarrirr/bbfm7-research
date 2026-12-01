import Swarm.Contributions.BBFM7LiteralCarryDominator
import Swarm.Contributions.BBFM7UnboundedCoarseTable

/-! Pay the explicit fine residual and the entire finite-band coarse
suffix without stochastic independence or an assumed hdom field.
All tail sums below are finite, at the actual physical depth. -/

open Finset Set
open scoped BigOperators

namespace Swarm.BBFM7.LiteralCarryResiduals

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open SourcePathKernel.AllTiltDisplacement
open RetainedFourier RetainedFourier.GoodPath
open ReferenceVariance OuterReferenceMoments
open ExcessDecoder ClippedGeometricLaw SourceDeficitWindow
open DirectedScalarReplay DirectedFiniteDominator
open FiniteCarryResidual SourceDeficitPayment
open FiniteMeanCompletion UnboundedSourceDeficit UnboundedCoarseTable
open ExactWindowCarry LiteralCarryDominator

noncomputable section

lemma lossCoeff_logistic (lam : ℝ) (i : ℕ) :
    lossCoeff lam (Real.exp (-lam)) i =
      2*(lam*(2:ℝ)^i)*(ReferenceVariance.p (lam*(2:ℝ)^i)-
        ReferenceVariance.p (2*(lam*(2:ℝ)^i))) := by
  have ht : levelTilt i (Real.exp (-lam))=Real.exp (-(lam*(2:ℝ)^i)) := by
    rw [tilt_exp,neg_mul]
  have h2 : (Real.exp (-(lam*(2:ℝ)^i)))^2=
      Real.exp (-(2*(lam*(2:ℝ)^i))) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  unfold lossCoeff
  rw [ht,h2,probability_exp_neg,probability_exp_neg]
  ring

lemma logistic_drop (t : ℝ) (ht : 0≤t) :
    ReferenceVariance.p t-ReferenceVariance.p (2*t)≤t/4 := by
  let f : ℝ → ℝ := fun x => ReferenceVariance.p x+x/4
  have hd (x : ℝ) : HasDerivAt f (-ReferenceVariance.v x+1/4) x := by
    simpa [f] using (p_deriv x).add ((hasDerivAt_id x).div_const (4:ℝ))
  have hf : Continuous f :=
    continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [(hd x).deriv]; linarith only [v_le_quarter x])
  have h := hm (show t∈Ici (0:ℝ) from ht)
    (show 2*t∈Ici (0:ℝ) by change 0≤2*t; positivity)
    (show t≤2*t by linarith)
  change ReferenceVariance.p t+t/4≤ReferenceVariance.p (2*t)+(2*t)/4 at h
  linarith only [h]

lemma lossCoeff_fine (lam : ℝ) (hl : 0≤lam) (i : ℕ) :
    lossCoeff lam (Real.exp (-lam)) i≤(lam*(2:ℝ)^i)^2/2 := by
  rw [lossCoeff_logistic]
  have ht : 0≤lam*(2:ℝ)^i := by positivity
  have h := mul_le_mul_of_nonneg_left (logistic_drop _ ht)
    (show 0≤2*(lam*(2:ℝ)^i) by positivity)
  nlinarith only [h]

lemma fine_prob (lam : ℝ) (i : ℕ) (ht : lam*(2:ℝ)^i≤1/2) :
    (1/3:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))) := by
  rw [tilt_exp,neg_mul]
  have h := Real.add_one_le_exp (-(lam*(2:ℝ)^i))
  change (1/3:ℝ)≤Real.exp (-(lam*(2:ℝ)^i))/
    (1+Real.exp (-(lam*(2:ℝ)^i)))
  apply (le_div_iff₀ (by positivity)).2
  linarith only [h,ht]

lemma geometric_fine_sum (lam : ℝ) (s : ℕ) :
    (∑ i ∈ range s,(lam*(2:ℝ)^i)^2/2)≤(lam*(2:ℝ)^s)^2/6 := by
  induction s with
  | zero => simp; positivity
  | succ s ih =>
    rw [Finset.sum_range_succ,pow_succ]
    nlinarith only [ih]

lemma fine_stride_le (lam : ℝ) (hl : 0≤lam) {i s : ℕ} (hi : i≤s) :
    lam*(2:ℝ)^i≤lam*(2:ℝ)^s :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi) hl

/-- The actual residual built by actual_hdom_none has the exact #422
finePay bound, for any physical pivot whose omitted prefix ends below
the prescribed cutoff. The omitted prefix may be empty. -/
theorem actual_fineResidual_payment (D m s : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b : ℚ) (cut : ℕ) (hc : cut≤4) (hsD : s≤D)
    (hs : s=0 ∨ lam*(2:ℝ)^s≤1/4096) :
    actualNorm D m (Real.exp (-lam))
      (fineResidual s (cut+13) (weights a b) lam (Real.exp (-lam)))≤
        (finePay (rows a b 19) cut:ℝ) := by
  let z := Real.exp (-lam)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp (i : ℕ) (hi : i<s) : (1/3:ℝ)≤SmallTilt.prob (levelTilt i z) := by
    apply fine_prob
    rcases hs with h|h
    · omega
    · have hle := fine_stride_le lam hl.le (Nat.le_of_lt hi)
      linarith only [hle,h]
  have hsum : (∑ i ∈ range s,lossCoeff lam z i)≤1/(6*(4096:ℝ)^2) := by
    rcases hs with h|h
    · simp [h] <;> norm_num
    · calc
        _ ≤ ∑ i ∈ range s,(lam*(2:ℝ)^i)^2/2 :=
          Finset.sum_le_sum (fun i _ => lossCoeff_fine lam hl.le i)
        _ ≤ (lam*(2:ℝ)^s)^2/6 := geometric_fine_sum lam s
        _ ≤ _ := by
          have hsq := pow_le_pow_left₀ (show 0≤lam*(2:ℝ)^s by positivity) h 2
          norm_num at hsq ⊢
          linarith only [hsq]
  have hP : actualNorm D m z (previous s)≤8 := by
    by_cases h0 : s=0
    · unfold actualNorm
      rw [show (fun l => (previous s l)^2)=(fun _ : ℕ → ℕ => (0:ℝ)) by
        funext l; simp [previous,h0]]
      rw [joint_const D m m 0 le_rfl z hz.le]
      norm_num
    · have hi : s-1<s := by omega
      have hnorm := actual_fine_lag_norm D m (s-1) z hz hz1
        (by omega) (hp _ hi)
      simpa [previous,h0] using hnorm
  let c := adjoint (cut+13) (weights a b) 0/2
  have hc0 : 0≤c :=
    div_nonneg (adjoint_nonneg _ _ (weights_nonneg a b) 0) (by norm_num)
  have he := predecessor_coeff a b cut hc
  have h := actual_finePay_budget D m z hz hz1 (rows a b 19) cut
    (range s) (lossCoeff lam z)
    (fun i hi => by have := mem_range.mp hi; omega)
    (fun i hi => hp i (mem_range.mp hi))
    (fun i _ => lossCoeff_nonneg lam z hl.le hz hz1 i)
    hsum (previous s) hP c hc0 he
  exact h

/-- Literal capacity controls the scaled loss on a coarse physical
layer, pathwise, not only in expectation. -/
lemma coarse_path_cap (D m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (hi : i<D) (l : ℕ → ℕ) (hcap : CapOK D m l) :
    lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ)≤
      2*((m:ℝ)*lam)*Real.exp (-(lam*(2:ℝ)^i)) := by
  let t := lam*(2:ℝ)^i
  let z := Real.exp (-lam)
  have hp : ReferenceVariance.p t≤Real.exp (-t) := by
    rw [← probability_exp_neg]
    exact prob_le_tilt _ (Real.exp_pos _).le
  have hc : (l i:ℝ)*(2:ℝ)^i≤(m:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (hcap i hi)).trans
      (Nat.div_mul_le_self m (2^i))
  have h0 : 0≤t := by dsimp [t]; positivity
  have ha : lossCoeff lam z i≤2*t*Real.exp (-t) := by
    rw [lossCoeff_logistic]
    change 2*t*(ReferenceVariance.p t-ReferenceVariance.p (2*t))≤_
    have h := p_nonneg (2*t)
    exact mul_le_mul_of_nonneg_left (by linarith only [hp,h]) (by positivity)
  calc
    _≤(2*t*Real.exp (-t))*(l i:ℝ) :=
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _=(2*Real.exp (-t))*((l i:ℝ)*(2:ℝ)^i*lam) := by dsimp [t]; ring
    _≤(2*Real.exp (-t))*((m:ℝ)*lam) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hl.le) (by positivity)
    _=_ := by dsimp [t]; ring

lemma exp64_small : Real.exp (-64)≤1/(2:ℝ)^64 := by
  have h2 : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have h64 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 64
  rw [← Real.exp_nat_mul] at h64
  norm_num at h64
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by positivity) h64

/-- The finite-count beyond-table pad 10^-8 is unconditional on CapOK.
In particular it pays every omitted high layer, not a bounded-depth
sample and not a probabilistic tail assumption. -/
theorem finite_high_suffix_payment (D m i0 h : ℕ) (lam : ℝ) (hl : 0<lam)
    (hN : (m:ℝ)*lam≤400) (hD : i0+h≤D)
    (ht : 64≤lam*(2:ℝ)^i0)
    (l : ℕ → ℕ) (hcap : CapOK D m l) :
    (∑ j ∈ range h,lossCoeff lam (Real.exp (-lam)) (i0+j)*
      (l (i0+j):ℝ))≤1/10^8 := by
  let t := lam*(2:ℝ)^i0
  have he : Real.exp (-t)≤1/(2:ℝ)^64 :=
    (Real.exp_le_exp.mpr (by dsimp [t]; linarith only [ht])).trans exp64_small
  have hcut : Real.exp (-t)≤1/4 := by norm_num at he; linarith only [he]
  have hs := exp_high_sum h t hcut
  calc
    _≤∑ j ∈ range h,2*((m:ℝ)*lam)*Real.exp (-(lam*(2:ℝ)^(i0+j))) :=
      Finset.sum_le_sum (fun j hj => coarse_path_cap D m (i0+j) lam hl
        (by have := mem_range.mp hj; omega) l hcap)
    _≤∑ j ∈ range h,800*Real.exp (-(t*(2:ℝ)^j)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [show lam*(2:ℝ)^(i0+j)=t*(2:ℝ)^j by dsimp [t]; rw [pow_add]; ring]
      change 2*((m:ℝ)*lam)*Real.exp (-(t*(2:ℝ)^j))≤_
      exact mul_le_mul_of_nonneg_right (by linarith only [hN]) (Real.exp_pos _).le
    _=800*(∑ j ∈ range h,Real.exp (-(t*(2:ℝ)^j))) := by rw [Finset.mul_sum]
    _≤800*(2*Real.exp (-t)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _≤1/10^8 := by norm_num at he ⊢; linarith only [he]

/-- A finite selected-table row pays its exact physical coarse term
using N<=U and t_lower<=t. -/
theorem finite_row_cap (D m i : ℕ) (lam : ℝ) (hl : 0<lam)
    (hi : i<D) (U : ℚ) (hN : (m:ℝ)*lam≤(U:ℝ))
    (r : Row) (ht : 0<r.tl) (htl : (r.tl:ℝ)≤lam*(2:ℝ)^i)
    (ha : lossCoeff lam (Real.exp (-lam)) i≤(r.ac:ℝ))
    (hac : 0≤r.ac) (l : ℕ → ℕ) (hcap : CapOK D m l) :
    lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ)≤(up (r.ac*U/r.tl):ℝ) := by
  have htr : 0<(r.tl:ℝ) := by exact_mod_cast ht
  have hcapR : (l i:ℝ)*(2:ℝ)^i≤(m:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (hcap i hi)).trans
      (Nat.div_mul_le_self m (2^i))
  have hL : (l i:ℝ)≤(U:ℝ)/(r.tl:ℝ) := by
    apply (le_div_iff₀ htr).2
    calc
      _≤(l i:ℝ)*(lam*(2:ℝ)^i) :=
        mul_le_mul_of_nonneg_left htl (Nat.cast_nonneg _)
      _=((l i:ℝ)*(2:ℝ)^i)*lam := by ring
      _≤(m:ℝ)*lam := mul_le_mul_of_nonneg_right hcapR hl.le
      _≤_ := hN
  calc
    _≤(r.ac:ℝ)*(l i:ℝ) := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _≤(r.ac:ℝ)*((U:ℝ)/(r.tl:ℝ)) :=
      mul_le_mul_of_nonneg_left hL (by exact_mod_cast hac)
    _=((r.ac*U/r.tl:ℚ):ℝ) := by push_cast; ring
    _≤_ := by exact_mod_cast le_up (r.ac*U/r.tl)


private lemma filter_range_ge (n k : ℕ) :
    (List.range n).filter (fun i => decide (k≤i)) =
      (List.range (n-k)).map (fun i => k+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases hk : k≤n
    · have hsub : n+1-k=n-k+1 := by omega
      have he : k+(n-k)=n := by omega
      simp [hk,hsub,List.range_succ,List.map_append,he]
    · have hsub : n+1-k=0 := by omega
      have hsub' : n-k=0 := by omega
      simp [hk,hsub,hsub']

private lemma filter_coarse_rows (a b : ℚ) (cut : ℕ) (xs : List ℕ) :
    ((xs.map (row a b)).filter (fun r => decide (r.j>cut+12))) =
      (xs.filter (fun i => decide (cut+13≤i))).map (row a b) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases hi : cut+13≤i
    · have hi' : i>cut+12 := by omega
      simp [row_index,hi,hi',ih]
    · have hi' : ¬ i>cut+12 := by omega
      simp [row_index,hi,hi',ih]

lemma remainder_rows (a b : ℚ) (cut : ℕ) :
    remainder (rows a b 19) cut =
      (List.range (19-(cut+13))).map (fun j => row a b (cut+13+j)) := by
  unfold remainder rows
  rw [filter_coarse_rows,filter_range_ge,List.map_map] <;> rfl

private lemma list_sum_range (g : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map g).sum=∑ i ∈ range n,g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp

private lemma cast_sumQ_range (g : ℕ → ℚ) (n : ℕ) :
    (sumQ ((List.range n).map g):ℝ)=∑ i ∈ range n,(g i:ℝ) := by
  rw [UnboundedCoarseTable.sumQ_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Rat.cast_add,ih,
      Finset.sum_range_succ]
    simp

lemma coarseResidual_split (D s d h : ℕ) (lam z : ℝ)
    (hD : s+d+h≤D) (l : ℕ → ℕ) :
    coarseResidual D s d lam z l =
      (∑ j ∈ range h,lossCoeff lam z (s+d+j)*(l (s+d+j):ℝ))+
      (∑ j ∈ range (D-(s+d+h)),lossCoeff lam z (s+d+h+j)*(l (s+d+h+j):ℝ)) := by
  unfold coarseResidual
  have he : D-(s+d)=h+(D-(s+d+h)) := by omega
  rw [he,ExactWindowCarry.split_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show s+d+(h+j)=s+d+h+j by omega]

/-- Exact finite-band coarse remainder, including all physical rows
beyond the last table row. This removes the hcoarse premise from
actual_hdom_some. -/
theorem actual_coarseResidual_finite (D m s d : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b U : ℚ) (cut : ℕ) (hc : cut≤4)
    (hN : (m:ℝ)*lam≤(U:ℝ)) (hU : U≤400)
    (hD : s+d+(19-(cut+13))≤D)
    (htail : 64≤lam*(2:ℝ)^(s+d+(19-(cut+13))))
    (hrow : ∀ j<19-(cut+13),
      lossCoeff lam (Real.exp (-lam)) (s+d+j)≤weights a b (cut+13+j))
    (htl : ∀ j<19-(cut+13),
      0<(row a b (cut+13+j)).tl ∧
      ((row a b (cut+13+j)).tl:ℝ)≤lam*(2:ℝ)^(s+d+j))
    (l : ℕ → ℕ) (hcap : CapOK D m l) :
    coarseResidual D s d lam (Real.exp (-lam)) l ≤
      (1/10^8:ℝ)+(sumQ ((remainder (rows a b 19) cut).map
        (fun r => up (r.ac*U/r.tl))):ℝ) := by
  let h := 19-(cut+13)
  let i0 := s+d+h
  have hU' : (U:ℝ)≤400 := by exact_mod_cast hU
  have hh := finite_high_suffix_payment D m i0 (D-i0) lam hl
    (hN.trans hU') (by dsimp [i0,h] at *; omega) htail l hcap
  have hmid : (∑ j ∈ range h,lossCoeff lam (Real.exp (-lam)) (s+d+j)*
      (l (s+d+j):ℝ))≤
      ∑ j ∈ range h,((up ((row a b (cut+13+j)).ac*U/
        (row a b (cut+13+j)).tl)):ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j<19-(cut+13) := mem_range.mp hj
    exact finite_row_cap D m (s+d+j) lam hl (by dsimp [h] at *; omega)
      U hN (row a b (cut+13+j)) (htl j hj').1 (htl j hj').2
      (hrow j hj') (by exact_mod_cast weights_nonneg a b (cut+13+j)) l hcap
  rw [coarseResidual_split D s d h lam (Real.exp (-lam)) hD l,
    remainder_rows,List.map_map,cast_sumQ_range]
  change _≤(1/10^8:ℝ)+∑ j ∈ range h,
    ((up ((row a b (cut+13+j)).ac*U/(row a b (cut+13+j)).tl)):ℝ)
  change (∑ j ∈ range (D-i0),lossCoeff lam (Real.exp (-lam)) (i0+j)*
    (l (i0+j):ℝ))≤1/10^8 at hh
  linarith only [hmid,hh]

/-- The hdom field of the finite branch, now derived entirely from
actual integer carry, literal coefficient enclosures and capacity.
Neither the fine nor coarse probability moments enter this inequality. -/
theorem actual_hdom_some_concrete (D m s p d : ℕ) (lam : ℝ) (hl : 0<lam)
    (a b U : ℚ) (cut : ℕ) (hc : cut≤4)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hN : (m:ℝ)*lam≤(U:ℝ)) (hU : U≤400)
    (hD : s+d+(19-(cut+13))≤D)
    (htail : 64≤lam*(2:ℝ)^(s+d+(19-(cut+13))))
    (hrow : ∀ i<d,lossCoeff lam (Real.exp (-lam)) (s+i)≤weights a b (p+i))
    (hcoarseRow : ∀ j<19-(cut+13),
      lossCoeff lam (Real.exp (-lam)) (s+d+j)≤weights a b (cut+13+j))
    (htl : ∀ j<19-(cut+13),
      0<(row a b (cut+13+j)).tl ∧
      ((row a b (cut+13+j)).tl:ℝ)≤lam*(2:ℝ)^(s+d+j))
    (l : ℕ → ℕ) (hcap : CapOK D m l) :
    scaledLoss D lam (Real.exp (-lam)) l ≤
      score (p+d) (C (terms (rows a b 19) cut U))
        (initial (rows a b 19) cut U:ℝ) (windowExcess m s p d l)+
      fineResidual s (p+d) (weights a b) lam (Real.exp (-lam)) l :=
  actual_hdom_some D m s p d lam (Real.exp (-lam)) a b U cut hc hsp hlen
    (by omega) hrow l
    (actual_coarseResidual_finite D m s d lam hl a b U cut hc
      hN hU hD htail hcoarseRow htl l hcap)

/-- Transport the *same* coarse residual from the carry decomposition to
both actual normalized payments already derived in #431. -/
theorem actual_coarseResidual_none (D m s d : ℕ) (lam : ℝ) (hl : 0<lam)
    (hm : 0<m) (a b N : ℚ) (cut : ℕ) (first : Bool)
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam))
    (hD : s+d+(19-(cut+13))≤D)
    (htail : 64≤lam*(2:ℝ)^(s+d+(19-(cut+13))))
    (hrow : ∀ j<19-(cut+13),
      let r := row a b (cut+13+j)
      let i := s+d+j
      0<r.tl ∧ (r.tl:ℝ)≤lam*(2:ℝ)^i ∧ lam*(2:ℝ)^i≤(r.tu:ℝ) ∧
      (r.pl:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) i≤(r.ac:ℝ)) :
    lossMoment D m (Real.exp (-lam)) first (coarseResidual D s d lam (Real.exp (-lam)))/
      Real.sqrt ((m:ℝ)*lam)≤(highPay (rows a b 19) N cut first:ℝ) := by
  let h := 19-(cut+13)
  let i0 := s+d+h
  let idx : Row → ℕ := fun r => s+d+(r.j-(cut+13))
  have hr : ∀ r∈remainder (rows a b 19) cut,
      idx r<D ∧ 0<r.tl ∧ (r.tl:ℝ)≤lam*(2:ℝ)^(idx r) ∧
      lam*(2:ℝ)^(idx r)≤(r.tu:ℝ) ∧
      (r.pl:ℝ)≤SmallTilt.prob (levelTilt (idx r) (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) (idx r)≤(r.ac:ℝ) := by
    intro r hr'
    rw [remainder_rows] at hr'
    rcases List.mem_map.mp hr' with ⟨j,hj,rfl⟩
    have hj' : j<h := by simpa [h] using hj
    have he : idx (row a b (cut+13+j))=s+d+j := by
      dsimp [idx]
      rw [row_index]
      omega
    rw [he]
    exact ⟨by dsimp [h] at *; omega,hrow j hj'⟩
  have hpay := actual_highPay_budget D m i0 (D-i0) cut lam hl hm
    (rows a b 19) idx N first hrt hroot (by dsimp [i0,h] at *; omega)
    htail hr
  have hf : (fun l : ℕ → ℕ =>
      ((remainder (rows a b 19) cut).map (fun r =>
        lossCoeff lam (Real.exp (-lam)) (idx r)*(l (idx r):ℝ))).sum+
      ∑ j ∈ range (D-i0),lossCoeff lam (Real.exp (-lam)) (i0+j)*(l (i0+j):ℝ)) =
      coarseResidual D s d lam (Real.exp (-lam)) := by
    funext l
    rw [remainder_rows,List.map_map,list_sum_range,
      coarseResidual_split D s d h lam (Real.exp (-lam)) hD l]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [Function.comp_apply,idx,row_index]
    rw [show cut+13+j-(cut+13)=j by omega]
  rw [hf] at hpay
  exact hpay


/-- All three literal unbounded signed-deficit budgets. The four old
source hypotheses hdom, hF, hH, hH1 are replaced by deterministic
physical-window geometry and individual outward row enclosures.
No moment or coupling premise is retained. -/
theorem actual_unbounded_dominator_of_geometry (D m s p d : ℕ)
    (lam : ℝ) (hl : 0<lam) (hm : 0<m)
    (a b N : ℚ) (cut : ℕ) (hc : cut≤4)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hD : s+d+(19-(cut+13))≤D)
    (hfine : s=0 ∨ lam*(2:ℝ)^s≤1/4096)
    (htail : 64≤lam*(2:ℝ)^(s+d+(19-(cut+13))))
    (hrt : 0<(sqrtDown N:ℝ))
    (hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam))
    (hr : ∀ r∈selected (rows a b 19) cut,0≤r.rho ∧ r.rho<1)
    (hK : ∀ i<d,levelRow (s+i) m≤K (uterms (rows a b 19) cut m) (p+i))
    (hR : ∀ i<d,rho (levelTilt (s+i) (Real.exp (-lam)))≤
      R (uterms (rows a b 19) cut m) (p+i))
    (hrow : ∀ i<d,lossCoeff lam (Real.exp (-lam)) (s+i)≤weights a b (p+i))
    (hcoarse : ∀ j<19-(cut+13),
      let r := row a b (cut+13+j)
      let i := s+d+j
      0<r.tl ∧ (r.tl:ℝ)≤lam*(2:ℝ)^i ∧ lam*(2:ℝ)^i≤(r.tu:ℝ) ∧
      (r.pl:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) i≤(r.ac:ℝ)) :
    let q := dominator (rows a b 19) N cut 4 none
    actualNorm D m (Real.exp (-lam)) (fun l => lam*meanLoss D (Real.exp (-lam)) l-4)/
      Real.sqrt ((m:ℝ)*lam)≤(q.1:ℝ) ∧
    jointExpect D m m 0 (Real.exp (-lam)) (fun l => max 0 (lam*meanLoss D (Real.exp (-lam)) l-4))/
      Real.sqrt ((m:ℝ)*lam)≤(q.2.1:ℝ) ∧
    actualNorm D m (Real.exp (-lam)) (fun l => max 0 (lam*meanLoss D (Real.exp (-lam)) l-4))/
      Real.sqrt ((m:ℝ)*lam)≤(q.2.2:ℝ) := by
  let z := Real.exp (-lam)
  let n := (m:ℝ)*lam
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrt' : 0<Real.sqrt n := hrt.trans_le hroot
  have hF := actual_fineResidual_payment D m s lam hl a b cut hc (by omega) hfine
  rw [← hlen] at hF
  have hH := actual_coarseResidual_none D m s d lam hl hm a b N cut false
    hrt hroot hD htail hcoarse
  have hH1 := actual_coarseResidual_none D m s d lam hl hm a b N cut true
    hrt hroot hD htail hcoarse
  have hH' : actualNorm D m z (coarseResidual D s d lam z)≤
      Real.sqrt n*(highPay (rows a b 19) N cut false:ℝ) := by
    have hdiv : actualNorm D m z (coarseResidual D s d lam z)/Real.sqrt n≤
        (highPay (rows a b 19) N cut false:ℝ) := by simpa [lossMoment,z,n] using hH
    simpa only [mul_comm] using (div_le_iff₀ hrt').1 hdiv
  have hH1' : jointExpect D m m 0 z (coarseResidual D s d lam z)≤
      Real.sqrt n*(highPay (rows a b 19) N cut true:ℝ) := by
    have hdiv : jointExpect D m m 0 z (coarseResidual D s d lam z)/Real.sqrt n≤
        (highPay (rows a b 19) N cut true:ℝ) := by simpa [lossMoment,z,n] using hH1
    simpa only [mul_comm] using (div_le_iff₀ hrt').1 hdiv
  exact actual_unbounded_dominator_of_rows D m s p d lam z n hl.le hz hz1
    a b N cut hc hsp hlen (by omega) hrt hroot hr hK hR hrow hF hH' hH1'


private lemma up_le_grid (x : ℚ) : up x≤x+1/(grid:ℚ) := by
  unfold up down
  have hg : (0:ℚ)<grid := by norm_num [grid]
  have hf := Int.lt_floor_add_one (-x*(grid:ℚ))
  have hn : -((⌊-x*(grid:ℚ)⌋:ℤ):ℚ)≤x*(grid:ℚ)+1 := by
    linarith only [hf]
  calc
    _= -((⌊-x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ) := by ring
    _≤(x*(grid:ℚ)+1)/(grid:ℚ) := div_le_div_of_nonneg_right hn hg.le
    _=_ := by field_simp [ne_of_gt hg]

lemma row_weight_cap (a b : ℚ) (hb0 : 0≤b) (hb : b≤1) (j : ℕ) :
    weights a b j≤(((2:ℝ)^j)/4096)^2/2+1/(grid:ℝ) := by
  let w : ℚ := (2:ℚ)^j/4096
  let tu : ℚ := b*w
  have hw : 0≤w := by dsimp [w]; positivity
  have ht : 0≤tu := mul_nonneg hb0 hw
  have ht' : tu≤w := by simpa [tu] using mul_le_mul_of_nonneg_right hb hw
  have hcap : (row a b j).ac≤tu^2/2+1/(grid:ℚ) := by
    unfold row
    dsimp only
    apply max_le
    · positivity
    · apply (up_le_grid _).trans
      apply add_le_add_right
      change 2*tu*min _ (tu/4)≤tu^2/2
      calc
        _≤2*tu*(tu/4) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _=_ := by ring
  have hsq := pow_le_pow_left₀ ht ht' 2
  have hh : (row a b j).ac≤w^2/2+1/(grid:ℚ) := by
    linarith only [hcap,hsq]
  unfold weights
  exact_mod_cast hh

private lemma pow2_sum (n : ℕ) :
    (∑ j ∈ range n,(2:ℝ)^j)=(2:ℝ)^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

private lemma inv2_sum (n : ℕ) :
    (∑ j ∈ range n,1/(2:ℝ)^(j+1))=1-1/(2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,pow_succ]
    field_simp
    ring

/-- Uniform analytic proof of the finite 1/40 residual allowance.
No cell enumeration is necessary for this part. -/
theorem finite_finePay_cap (a b : ℚ) (hb0 : 0≤b) (hb : b≤1)
    (cut : ℕ) (hc : cut≤4) :
    (finePay (rows a b 19) cut:ℝ)≤1/40 := by
  let n := cut+13
  have hsum : adjoint n (weights a b) 0/2≤1/512+1/(grid:ℝ) := by
    unfold adjoint
    simp only [zero_le,if_true,Nat.sub_zero]
    rw [Finset.sum_div]
    calc
      _≤∑ j ∈ range n,((2:ℝ)^j/(4*4096^2)+1/((grid:ℝ)*(2:ℝ)^(j+1))) := by
        apply Finset.sum_le_sum
        intro j _
        have h := row_weight_cap a b hb0 hb j
        have h1 := div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right h (show 0≤(2:ℝ)^j by positivity))
          (by norm_num : (0:ℝ)≤2)
        calc
          _≤((((2:ℝ)^j)/4096)^2/2+1/(grid:ℝ))/(2:ℝ)^j/2 := h1
          _=_ := by rw [pow_succ]; field_simp; ring
      _=(∑ j ∈ range n,(2:ℝ)^j)/(4*4096^2)+
        (∑ j ∈ range n,1/(2:ℝ)^(j+1))/(grid:ℝ) := by
        rw [Finset.sum_add_distrib,Finset.sum_div,Finset.sum_div]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=((2:ℝ)^n-1)/(4*4096^2)+(1-1/(2:ℝ)^n)/(grid:ℝ) := by
        rw [pow2_sum,inv2_sum]
      _≤_ := by
        have hp : (2:ℝ)^n≤(2:ℝ)^17 :=
          pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by dsimp [n]; omega)
        have hi : 0≤1/(2:ℝ)^n := by positivity
        norm_num [grid] at hp ⊢
        linarith only [hp,hi]
  have hceq := predecessor_coeff a b cut hc
  unfold finePay
  push_cast
  rw [← hceq]
  change 4/(3*4096^2)+8*(adjoint n (weights a b) 0/2)≤1/40
  norm_num [grid] at hsum ⊢
  linarith only [hsum]

/-- Literal finite-band endpoint with both source hypotheses hdom and
hres discharged. The only remaining inputs are deterministic scalar
row enclosures, geometric coverage and the comparator's ratio guards. -/
theorem actual_finite_dominator_of_geometry (D m s p d : ℕ)
    (lam : ℝ) (hl : 0<lam) (a b N U : ℚ) (cut : ℕ) (hc : cut≤4)
    (hb0 : 0≤b) (hb : b≤1) (hU0 : 0≤U)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hN : (m:ℝ)*lam≤(U:ℝ)) (hU : U≤400)
    (hD : s+d+(19-(cut+13))≤D)
    (hfine : s=0 ∨ lam*(2:ℝ)^s≤1/4096)
    (htail : 64≤lam*(2:ℝ)^(s+d+(19-(cut+13))))
    (ht : ∀ r∈rows a b 19,0<r.tl)
    (hr : ∀ r∈selected (rows a b 19) cut,0≤r.rho ∧ r.rho<1)
    (hK : ∀ i<d,levelRow (s+i) m≤K (terms (rows a b 19) cut U) (p+i))
    (hR : ∀ i<d,rho (levelTilt (s+i) (Real.exp (-lam)))≤
      R (terms (rows a b 19) cut U) (p+i))
    (hrow : ∀ i<d,lossCoeff lam (Real.exp (-lam)) (s+i)≤weights a b (p+i))
    (hcoarse : ∀ j<19-(cut+13),
      lossCoeff lam (Real.exp (-lam)) (s+d+j)≤weights a b (cut+13+j))
    (htl : ∀ j<19-(cut+13),
      0<(row a b (cut+13+j)).tl ∧
      ((row a b (cut+13+j)).tl:ℝ)≤lam*(2:ℝ)^(s+d+j)) :
    let q := dominator (rows a b 19) N cut 4 (some U)
    actualNorm D m (Real.exp (-lam)) (fun l => lam*meanLoss D (Real.exp (-lam)) l-4)≤(q.1:ℝ) ∧
    jointExpect D m m 0 (Real.exp (-lam)) (fun l => max 0 (lam*meanLoss D (Real.exp (-lam)) l-4))≤(q.2.1:ℝ) ∧
    actualNorm D m (Real.exp (-lam)) (fun l => max 0 (lam*meanLoss D (Real.exp (-lam)) l-4))≤(q.2.2:ℝ) := by
  let z := Real.exp (-lam)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha : ∀ r∈rows a b 19,0≤r.ac := by
    intro r hr'
    rcases List.mem_map.mp hr' with ⟨j,hj,rfl⟩
    exact_mod_cast weights_nonneg a b j
  have hF := (actual_fineResidual_payment D m s lam hl a b cut hc (by omega) hfine).trans
    (finite_finePay_cap a b hb0 hb cut hc)
  rw [← hlen] at hF
  exact actual_finite_dominator_budget D m s p d lam z hl.le hz hz1 (by omega)
    (rows a b 19) N U cut hU0 ha ht hr
    (hlen.trans (terms_length a b U cut hc).symm) hK hR
    (fineResidual s (p+d) (weights a b) lam z)
    (fineResidual_nonneg s (p+d) (weights a b) lam z hl.le hz hz1 (weights_nonneg a b))
    (fun l hcap => actual_hdom_some_concrete D m s p d lam hl a b U cut hc
      hsp hlen hN hU hD htail hrow hcoarse htl l hcap) hF

#print axioms finite_finePay_cap
#print axioms actual_finite_dominator_of_geometry

#print axioms actual_unbounded_dominator_of_geometry

#print axioms actual_coarseResidual_finite
#print axioms actual_hdom_some_concrete
#print axioms actual_coarseResidual_none

#print axioms lossCoeff_fine
#print axioms actual_fineResidual_payment
#print axioms finite_high_suffix_payment
#print axioms finite_row_cap

end
end Swarm.BBFM7.LiteralCarryResiduals
