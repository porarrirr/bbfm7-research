import Swarm.Contributions.BBFM7UnboundedCoarseTable

/-! The source carry is eliminated by a backward adjoint on the actual
conditional excess window. The coefficients are the ones executed by
DirectedScalarReplay, not a new distribution or an assumed coupling. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.AdjointCarryTransport

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments ReferenceVariance
open ExcessDecoder FiniteCarryResidual SourceDeficitWindow
open DirectedScalarReplay DirectedFiniteDominator
open ClippedGeometricLaw FiniteMeanCompletion
open UnboundedSourceDeficit UnboundedCoarseTable

noncomputable section
set_option maxHeartbeats 8000000

/-- Backward adjoint of the half-carry operator, with finite horizon. -/
def adj (a : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => a i + adj a (i+1) n/2

lemma adj_nonneg (a : ℕ → ℝ) (ha : ∀ i, 0≤a i) (i n : ℕ) :
    0≤adj a i n := by
  induction n generalizing i with
  | zero => simp [adj]
  | succ n ih =>
    exact add_nonneg (ha i) (div_nonneg (ih (i+1)) (by norm_num))

lemma adj_shift (a : ℕ → ℝ) (i n : ℕ) :
    adj (fun j => a (j+1)) i n=adj a (i+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [adj, ih]

lemma adj_sum (a : ℕ → ℝ) (i n : ℕ) :
    adj a i n = ∑ j∈range n, a (i+j)/(2:ℝ)^j := by
  induction n generalizing i with
  | zero => simp [adj]
  | succ n ih =>
    rw [adj, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero,pow_zero,div_one]
    rw [Finset.sum_div]
    have h : (∑ j∈range n,a (i+1+j)/(2:ℝ)^j/2) =
        ∑ j∈range n,a (i+(j+1))/(2:ℝ)^(j+1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show i+1+j=i+(j+1) by omega,pow_succ]
      field_simp
    rw [h]
    ring

/-- Centering by one absorbs every half-unit rounding carry. This
finite telescope allows signed centered lags and uses no probability. -/
theorem adjoint_centered (n : ℕ) (a y e : ℕ → ℝ) (P : ℝ)
    (ha : ∀ i,0≤a i)
    (hfirst : 0<n → y 0≤P/2+e 0)
    (hstep : ∀ i, i+1<n → y (i+1)≤y i/2+e (i+1)) :
    (∑ i∈range n,a i*y i)≤
      (∑ i∈range n,adj a i (n-i)*e i)+adj a 0 n*P/2 := by
  induction n generalizing a y e P with
  | zero => simp [adj]
  | succ n ih =>
    have ht := ih (fun i => a (i+1)) (fun i => y (i+1))
      (fun i => e (i+1)) (y 0) (fun i => ha (i+1))
      (fun hn => hstep 0 (by omega))
      (fun i hi => by
        have h := hstep (i+1) (by omega)
        simpa only [Nat.add_assoc] using h)
    simp only [adj_shift] at ht
    have hc : 0≤adj a 0 (n+1) := adj_nonneg a ha 0 _
    have hm := mul_le_mul_of_nonneg_left (hfirst (by omega)) hc
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.zero_add] at *
    simp only [adj] at hm ⊢
    nlinarith only [ht,hm]

/-- The literal logistic coefficients themselves telescope exactly:
no table, no floor or probability assumption is needed. -/
theorem logistic_adjoint (lam : ℝ) (f : ℕ → ℝ) (i n : ℕ) :
    adj (fun j => 2*(lam*(2:ℝ)^j)*(f j-f (j+1))) i n =
      2*(lam*(2:ℝ)^i)*(f i-f (i+n)) := by
  induction n generalizing i with
  | zero => simp [adj]
  | succ n ih =>
    rw [adj, ih, pow_succ]
    rw [show i+1+n=i+(n+1) by omega]
    ring

lemma literal_lossCoeff (lam : ℝ) (i : ℕ) :
    lossCoeff lam (Real.exp (-lam)) i =
      2*(lam*(2:ℝ)^i)*(p (lam*(2:ℝ)^i)-p (lam*(2:ℝ)^(i+1))) := by
  unfold lossCoeff
  rw [levelTilt_exp_neg,D_eq,pow_two,← Real.exp_add]
  rw [show -(lam*(2:ℝ)^i)+ -(lam*(2:ℝ)^i)= -(lam*(2:ℝ)^(i+1)) by
    rw [pow_succ]; ring]
  rw [probability_exp_neg,probability_exp_neg]
  ring

theorem literal_logistic_adjoint (lam : ℝ) (i n : ℕ) :
    adj (lossCoeff lam (Real.exp (-lam))) i n =
      2*(lam*(2:ℝ)^i)*(p (lam*(2:ℝ)^i)-p (lam*(2:ℝ)^(i+n))) := by
  have he : lossCoeff lam (Real.exp (-lam)) =
      fun j => 2*(lam*(2:ℝ)^j)*(p (lam*(2:ℝ)^j)-p (lam*(2:ℝ)^(j+1))) := by
    funext j
    exact literal_lossCoeff lam j
  rw [he]
  exact logistic_adjoint lam (fun j => p (lam*(2:ℝ)^j)) i n

def predecessor (s : ℕ) (l : ℕ → ℕ) : ℝ :=
  if s=0 then 0 else (l (s-1):ℝ)

lemma predecessor_nonneg (s : ℕ) (l : ℕ → ℕ) : 0≤predecessor s l := by
  unfold predecessor
  split <;> positivity

def paddedLag (s padn : ℕ) (l : ℕ → ℕ) (q : ℕ) : ℝ :=
  if q<padn then 0 else (l (s+(q-padn)):ℝ)

lemma window_excess_present (m s padn d : ℕ) (l : ℕ → ℕ) (q : ℕ)
    (hq : padn≤q) (hqd : q<padn+d) :
    windowExcess m s padn d l q=excessOf m m l (s+(q-padn)) := by
  have h : q-padn<d := by omega
  simp [windowExcess,pad,trim,not_lt.mpr hq,h]

lemma window_excess_absent (m s padn d : ℕ) (l : ℕ → ℕ) (q : ℕ)
    (hq : q<padn) : windowExcess m s padn d l q=0 := by
  simp [windowExcess,pad,hq]

lemma padded_first (m s padn d : ℕ) (l : ℕ → ℕ)
    (hn : 0<padn+d) :
    paddedLag s padn l 0-1≤predecessor s l/2+
      (windowExcess m s padn d l 0:ℝ) := by
  by_cases hp : 0<padn
  · rw [window_excess_absent m s padn d l 0 hp]
    simp only [paddedLag, ite_eq_left hp, Nat.cast_zero, add_zero]
    linarith only [predecessor_nonneg s l]
  · have hp0 : padn=0 := by omega
    subst padn
    have he := window_excess_present m s 0 d l 0 (by omega) (by omega)
    rw [he]
    simp only [paddedLag,Nat.lt_irrefl,ite_false,Nat.sub_zero,Nat.add_zero]
    by_cases hs : s=0
    · subst s
      simp [predecessor, actual_root_excess]
    · have h := actual_lag_step m l (s-1)
      rw [show s-1+1=s by omega] at h
      simp only [predecessor,ite_eq_right hs]
      linarith only [h]

lemma padded_step (m s padn d : ℕ) (l : ℕ → ℕ)
    (hsp : s=0 ∨ padn=0) (q : ℕ) (hq : q+1<padn+d) :
    paddedLag s padn l (q+1)-1≤
      (paddedLag s padn l q-1)/2+
        (windowExcess m s padn d l (q+1):ℝ) := by
  by_cases ha : q+1<padn
  · have hq' : q<padn := by omega
    rw [window_excess_absent m s padn d l (q+1) ha]
    simp [paddedLag,ha,hq']
    norm_num
  · have hp : padn≤q+1 := by omega
    rw [window_excess_present m s padn d l (q+1) hp hq]
    by_cases hb : q<padn
    · have he : q+1-padn=0 := by omega
      have hs : s=0 := by omega
      rw [he,hs]
      simp only [paddedLag,ite_eq_left hb,ite_eq_right ha,he,Nat.zero_add,
        actual_root_excess]
      linarith
    · have he : q+1-padn=(q-padn)+1 := by omega
      have hh := actual_lag_step m l (s+(q-padn))
      simp only [paddedLag,ite_eq_right ha,ite_eq_right hb,he]
      rw [show s+(q-padn+1)=s+(q-padn)+1 by omega]
      linarith only [hh]

lemma split_sum (f : ℕ → ℝ) (a b : ℕ) :
    (∑ i∈range (a+b),f i)=
      (∑ i∈range a,f i)+(∑ i∈range b,f (a+i)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

lemma padded_weighted_sum (a : ℕ → ℝ) (s padn d : ℕ) (l : ℕ → ℕ) :
    (∑ q∈range (padn+d),a q*paddedLag s padn l q)=
      ∑ i∈range d,a (padn+i)*(l (s+i):ℝ) := by
  rw [split_sum]
  have hz : (∑ q∈range padn,a q*paddedLag s padn l q)=0 := by
    apply Finset.sum_eq_zero
    intro q hq
    simp [paddedLag,Finset.mem_range.mp hq]
  rw [hz,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  simp [paddedLag,show ¬padn+i<padn by omega]

/-- Direct actual-window carry transport, including absent fine rows.
This is pointwise on the literal source excessOf, not on an artificial
independent comparator. In particular CapOK is not an input. -/
theorem actual_window_payment (m s padn d : ℕ) (lam z : ℝ)
    (a : ℕ → ℝ) (l : ℕ → ℕ) (hsp : s=0 ∨ padn=0)
    (ha : ∀ q,0≤a q)
    (hrow : ∀ i<d, lossCoeff lam z (s+i)≤a (padn+i)) :
    (∑ i∈range d,lossCoeff lam z (s+i)*(l (s+i):ℝ))≤
      (∑ q∈range (padn+d),a q)+
      (∑ q∈range (padn+d),adj a q (padn+d-q)*
        (windowExcess m s padn d l q:ℝ))+
      adj a 0 (padn+d)*predecessor s l/2 := by
  have h := adjoint_centered (padn+d) a
    (fun q => paddedLag s padn l q-1)
    (fun q => (windowExcess m s padn d l q:ℝ))
    (predecessor s l) ha
    (padded_first m s padn d l) (padded_step m s padn d l hsp)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at h
  rw [padded_weighted_sum] at h
  have hm : (∑ i∈range d,lossCoeff lam z (s+i)*(l (s+i):ℝ))≤
      ∑ i∈range d,a (padn+i)*(l (s+i):ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hrow i (Finset.mem_range.mp hi))
      (Nat.cast_nonneg _)
  linarith only [h,hm]

def table (a b : ℚ) : List Row := (List.range 19).map (row a b)
def weight (a b : ℚ) (q : ℕ) : ℝ := ((row a b q).ac:ℝ)

lemma weight_eq (a b : ℚ) (q : ℕ) : ((row a b q).ac:ℝ)=weight a b q := rfl

lemma weight_nonneg (a b : ℚ) (q : ℕ) : 0≤weight a b q := by
  unfold weight
  apply Rat.cast_nonneg.mpr
  change 0≤max 0 _
  exact le_max_left _ _

lemma row_index (a b : ℚ) (q : ℕ) : (row a b q).j=q := rfl

/-- The selected table really is the initial consecutive relative rows. -/
lemma selected_exact (a b : ℚ) (cut : ℕ) (hc : 1≤cut) (hc' : cut≤4) :
    selected (table a b) cut=(List.range (cut+13)).map (row a b) := by
  interval_cases cut <;> rfl

lemma table_length (a b : ℚ) (cut m : ℕ) (hc : 1≤cut) (hc' : cut≤4) :
    (uterms (table a b) cut m).length=cut+13 := by
  simp [uterms,selected_exact a b cut hc hc']

lemma table_initial (a b : ℚ) (cut : ℕ) (hc : 1≤cut) (hc' : cut≤4) :
    (uinitial (table a b) cut:ℝ)=∑ j∈range (cut+13),weight a b j := by
  rw [uinitial,selected_exact a b cut hc hc']
  have h (n : ℕ) :
      (sumQ (((List.range n).map (row a b)).map Row.ac):ℝ)=
        ∑ j∈range n,weight a b j := by
    rw [sumQ_eq_sum]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_append,List.sum_append,
        Rat.cast_add,Finset.sum_range_succ]
      simpa [weight,sumQ_eq_sum] using congrArg (fun x : ℝ => x+weight a b n) ih
  exact h _

lemma range_filter_ge (n q : ℕ) :
    (List.range n).filter (fun j => q ≤ j) =
      (List.range (n-q)).map (fun j => q+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hqn : q ≤ n
    · rw [ih]
      have hs : n+1-q = n-q+1 := by omega
      rw [hs, List.range_succ, List.map_append]
      simp [hqn, Nat.add_sub_cancel' hqn]
    · have hq : n+1-q = 0 := by omega
      have hempty : (List.range n).filter (fun j => q ≤ j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj hjq
        simp at hjq
        have hjn : j < n := List.mem_range.mp hj
        omega
      rw [hempty]
      have hlast : (List.filter (fun j => q ≤ j) [n]) = [] := by
        simp [hqn]
      rw [hlast, hq]
      simp

lemma list_sum_range_eq_finset (f : ℕ → ℚ) (n : ℕ) :
    (List.map f (List.range n)).sum = ∑ i∈range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.sum_range_succ, Finset.sum_range_succ, ih]

lemma coeff_row_sum (a b : ℚ) (cut q : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) :
    coeff (selected (table a b) cut) (row a b q) =
      ∑ i∈range (cut+13-q), ((row a b (q+i)).ac)/(2:ℚ)^i := by
  rw [coeff,selected_exact a b cut hc hc']
  rw [row_index a b q]
  rw [List.filter_map]
  have hf : ((fun s => decide (q ≤ s.j)) ∘ row a b) = fun j => decide (q≤j) := rfl
  rw [hf,range_filter_ge]
  simp only [List.map_map]
  rw [sumQ_eq_sum]
  rw [list_sum_range_eq_finset]
  apply Finset.sum_congr rfl
  intro i hi
  simp [row_index]

lemma coeff_row_adj (a b : ℚ) (cut q : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) :
    ((coeff (selected (table a b) cut) (row a b q):ℚ):ℝ) =
      adj (weight a b) q (cut+13-q) := by
  rw [coeff_row_sum a b cut q hc hc',adj_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [weight_eq]

lemma uterms_coeff (a b : ℚ) (cut m j : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) (hj : j<cut+13) :
    C (uterms (table a b) cut m) j =
      (coeff (selected (table a b) cut) (row a b j):ℝ) := by
  interval_cases cut <;> interval_cases j <;> rfl

lemma terms_coeff (a b U : ℚ) (cut j : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) (hj : j<cut+13) :
    C (terms (table a b) cut U) j =
      (coeff (selected (table a b) cut) (row a b j):ℝ) := by
  interval_cases cut <;> interval_cases j <;> rfl

/-- Literal equality of the backward adjoint and the coefficient that
the existing rational fold computes. Only finite index equalities
are reduced, not the transcendental row data or a curvature oracle. -/
lemma table_coeff (a b U : ℚ) (cut m j : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) (hj : j<cut+13) :
    C (uterms (table a b) cut m) j=adj (weight a b) j (cut+13-j) ∧
    C (terms (table a b) cut U) j=adj (weight a b) j (cut+13-j) := by
  constructor
  · rw [uterms_coeff a b cut m j hc hc' hj]
    exact coeff_row_adj a b cut j hc hc'
  · rw [terms_coeff a b U cut j hc hc' hj]
    exact coeff_row_adj a b cut j hc hc'

lemma table_predecessor_sum (a b : ℚ) (n : ℕ) :
    (sumQ (((List.range n).map (row a b)).map
      (fun r => r.ac/(2:ℚ)^(r.j+1))):ℝ)=
      ∑ j∈range n,weight a b j/(2:ℝ)^(j+1) := by
  rw [sumQ_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,
      Rat.cast_add,Finset.sum_range_succ]
    have hi := congrArg (fun x : ℝ =>
      x+weight a b n/(2:ℝ)^(n+1)) ih
    simpa [weight,row_index] using hi

lemma table_predecessor (a b : ℚ) (cut : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) :
    adj (weight a b) 0 (cut+13)/2 =
      (sumQ ((selected (table a b) cut).map
        (fun r => r.ac/(2:ℚ)^(r.j+1))):ℝ) := by
  rw [adj_sum,Finset.sum_div,selected_exact a b cut hc hc',
    table_predecessor_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.zero_add,div_div,pow_succ]

def carryCoeff (a b : ℚ) (cut : ℕ) : ℝ :=
  (sumQ ((selected (table a b) cut).map
    (fun r => r.ac/(2:ℚ)^(r.j+1))):ℝ)

lemma carryCoeff_nonneg (a b : ℚ) (cut : ℕ)
    (hc : 1≤cut) (hc' : cut≤4) : 0≤carryCoeff a b cut := by
  unfold carryCoeff
  rw [← table_predecessor a b cut hc hc']
  exact div_nonneg (adj_nonneg _ (weight_nonneg a b) _ _) (by norm_num)

/-- The actual window, with the exact rational none-branch score.
This discharges the carry part of hdom in actual_unbounded_dominator_budget. -/
theorem actual_table_window (m s padn d cut : ℕ) (lam z : ℝ) (a b : ℚ)
    (l : ℕ → ℕ) (hc : 1≤cut) (hc' : cut≤4)
    (hlen : padn+d=cut+13) (hsp : s=0 ∨ padn=0)
    (hrow : ∀ i<d, lossCoeff lam z (s+i)≤weight a b (padn+i)) :
    (∑ i∈range d,lossCoeff lam z (s+i)*(l (s+i):ℝ))≤
      score (padn+d) (C (uterms (table a b) cut m))
        (uinitial (table a b) cut:ℝ) (windowExcess m s padn d l)+
      carryCoeff a b cut*predecessor s l := by
  have h := actual_window_payment m s padn d lam z (weight a b) l hsp
    (weight_nonneg a b) hrow
  rw [hlen] at h ⊢
  rw [← table_initial a b cut hc hc'] at h
  have he : (∑ q∈range (cut+13),adj (weight a b) q (cut+13-q)*
        (windowExcess m s padn d l q:ℝ))=
      ∑ q∈range (cut+13),C (uterms (table a b) cut m) q*
        (windowExcess m s padn d l q:ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [(table_coeff a b 0 cut m q hc hc' (Finset.mem_range.mp hq)).1]
  rw [he] at h
  have hp := table_predecessor a b cut hc hc'
  change adj (weight a b) 0 (cut+13)/2=carryCoeff a b cut at hp
  unfold score
  rw [show adj (weight a b) 0 (cut+13)*predecessor s l/2=
    carryCoeff a b cut*predecessor s l by rw [← hp]; ring] at h
  exact h

def actualFine (s cut : ℕ) (lam z : ℝ) (a b : ℚ) (l : ℕ → ℕ) : ℝ :=
  (∑ i∈range s,lossCoeff lam z i*(l i:ℝ))+
    carryCoeff a b cut*predecessor s l

def actualCoarse (D s d : ℕ) (lam z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ i∈range (D-(s+d)),lossCoeff lam z (s+d+i)*(l (s+d+i):ℝ)

/-- The entire literal mean loss now satisfies hdom on the exact
executable none score, with the concrete fine and coarse functions.
Only outward row coefficient comparisons (not a stochastic or carry
hypothesis) are needed. Valid for every source path, not just support. -/
theorem actual_none_hdom (D m s padn d cut : ℕ) (lam z : ℝ) (a b : ℚ)
    (l : ℕ → ℕ) (hc : 1≤cut) (hc' : cut≤4)
    (hlen : padn+d=cut+13) (hsp : s=0 ∨ padn=0)
    (hD : s+d≤D)
    (hrow : ∀ i<d, lossCoeff lam z (s+i)≤weight a b (padn+i)) :
    scaledLoss D lam z l≤
      score (padn+d) (C (uterms (table a b) cut m))
        (uinitial (table a b) cut:ℝ) (windowExcess m s padn d l)+
      actualFine s cut lam z a b l+actualCoarse D s d lam z l := by
  have hw := actual_table_window m s padn d cut lam z a b l hc hc' hlen hsp hrow
  rw [scaledLoss_eq_sum]
  have hs : D=s+d+(D-(s+d)) := by omega
  conv_lhs => rw [hs,split_sum,split_sum _ s d]
  unfold actualFine actualCoarse
  linarith only [hw]

/-- The finite branch uses the identical affine coefficient list.
Its initial value adds exactly the omitted coarse capacity payment. -/
theorem finite_score_eq (m s padn d cut : ℕ) (a b U : ℚ) (l : ℕ → ℕ)
    (hc : 1≤cut) (hc' : cut≤4) (hlen : padn+d=cut+13) :
    score (padn+d) (C (terms (table a b) cut U))
      (initial (table a b) cut U:ℝ) (windowExcess m s padn d l)=
    score (padn+d) (C (uterms (table a b) cut m))
      (uinitial (table a b) cut:ℝ) (windowExcess m s padn d l)+
      (1/10^8:ℝ)+(sumQ ((remainder (table a b) cut).map
        (fun r => up (r.ac*U/r.tl))):ℝ) := by
  unfold score initial uinitial
  push_cast
  have h : (∑ j∈range (padn+d),C (terms (table a b) cut U) j*
      (windowExcess m s padn d l j:ℝ))=
      ∑ j∈range (padn+d),C (uterms (table a b) cut m) j*
      (windowExcess m s padn d l j:ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hq : j<cut+13 := by rw [← hlen]; exact Finset.mem_range.mp hj
    have he := table_coeff a b U cut m j hc hc' hq
    rw [he.1,he.2]
  rw [h]
  ring

/-- The actual finite hdom follows from the literal window transport
and the deterministic capacity payment of the omitted coarse suffix.
There is no missing carry, affine-score or probability-law premise. -/
theorem actual_finite_hdom (D m s padn d cut : ℕ) (lam z : ℝ) (a b U : ℚ)
    (l : ℕ → ℕ) (hc : 1≤cut) (hc' : cut≤4)
    (hlen : padn+d=cut+13) (hsp : s=0 ∨ padn=0) (hD : s+d≤D)
    (hrow : ∀ i<d, lossCoeff lam z (s+i)≤weight a b (padn+i))
    (hcoarse : actualCoarse D s d lam z l≤(1/10^8:ℝ)+
      (sumQ ((remainder (table a b) cut).map (fun r => up (r.ac*U/r.tl))):ℝ)) :
    scaledLoss D lam z l≤
      score (padn+d) (C (terms (table a b) cut U))
        (initial (table a b) cut U:ℝ) (windowExcess m s padn d l)+
      actualFine s cut lam z a b l := by
  have h := actual_none_hdom D m s padn d cut lam z a b l hc hc' hlen hsp hD hrow
  rw [finite_score_eq m s padn d cut a b U l hc hc' hlen]
  linarith only [h,hcoarse]

#print axioms literal_logistic_adjoint
#print axioms actual_window_payment
#print axioms actual_table_window
#print axioms actual_none_hdom
#print axioms actual_finite_hdom

end
end Swarm.BBFM7.AdjointCarryTransport
