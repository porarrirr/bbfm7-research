import Swarm.Contributions.BBFM7UnboundedSourceDeficit

/-! Center the binary carry recursion at one, and telescope against
the *backward adjoint* of the exact directed row coefficients.
This removes the pathwise hdom premise of the none-branch source
endpoint once the deterministic row enclosures are instantiated.
No independence of source lags, new probability law, or numerical
margin is used. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralCarryAdjoint

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open DirectedScalarReplay DirectedFiniteDominator FiniteMeanCompletion
open ClippedGeometricLaw SourceDeficitWindow ExcessDecoder
open FiniteCarryResidual SourceDeficitPayment UnboundedSourceDeficit

noncomputable section
set_option maxHeartbeats 4000000

/-- Finite backward convolution, with the exact zero terminal condition. -/
def adj (a : ℕ → ℝ) (n j : ℕ) : ℝ :=
  ∑ k ∈ range (n-j), a (j+k)/(2:ℝ)^k

lemma adj_nonneg (a : ℕ → ℝ) (n j : ℕ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ adj a n j := by
  unfold adj
  exact Finset.sum_nonneg (fun i _ => div_nonneg (ha _) (by positivity))

lemma adj_end (a : ℕ → ℝ) (n : ℕ) : adj a n n = 0 := by
  simp [adj]

lemma adj_step (a : ℕ → ℝ) (n j : ℕ) (hj : j<n) :
    adj a n j = a j + adj a n (j+1)/2 := by
  unfold adj
  rw [show n-j=(n-(j+1))+1 by omega,Finset.sum_range_succ']
  simp only [Nat.add_zero,pow_zero,div_one]
  have hs : (∑ k ∈ range (n-(j+1)),a (j+(k+1))/2^(k+1)) =
      (∑ k ∈ range (n-(j+1)),a (j+1+k)/2^k)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [show j+(k+1)=j+1+k by omega,pow_succ]
    ring
  rw [hs]
  ring

/-- The centered forward recurrence is dual to the backward adjoint.
The prefix boundary term is retained exactly; no double-sum exchange. -/
theorem centered_prefix (a c L e : ℕ → ℝ) (n : ℕ)
    (hc : ∀ j<n, 0≤c j)
    (hrec : ∀ j<n, L (j+1)-1≤(L j-1)/2+e j)
    (hadj : ∀ j<n, c j=a j+c (j+1)/2) :
    (∑ j ∈ range n,a j*(L (j+1)-1))+c n*(L n-1)/2 ≤
      c 0*(L 0-1)/2+∑ j ∈ range n,c j*e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun j hj => hc j (by omega))
      (fun j hj => hrec j (by omega)) (fun j hj => hadj j (by omega))
    have hm := mul_le_mul_of_nonneg_left (hrec n (by omega)) (hc n (by omega))
    have he : a n*(L (n+1)-1)+c (n+1)*(L (n+1)-1)/2 =
        c n*(L (n+1)-1) := by
      rw [hadj n (by omega)]
      ring
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    nlinarith only [hh,hm,he]

theorem adjoint_bound (a L e : ℕ → ℝ) (n : ℕ)
    (ha : ∀ i,0≤a i)
    (hrec : ∀ j<n,L (j+1)≤L j/2+1/2+e j) :
    (∑ j ∈ range n,a j*L (j+1)) ≤
      (∑ j ∈ range n,a j)+(∑ j ∈ range n,adj a n j*e j)+adj a n 0*L 0/2 := by
  have h := centered_prefix a (adj a n) L e n
    (fun j _ => adj_nonneg a n j ha)
    (fun j hj => by linarith only [hrec j hj])
    (fun j hj => adj_step a n j hj)
  rw [adj_end] at h
  simp only [zero_mul,zero_div,add_zero] at h
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib] at h
  have h0 := adj_nonneg a n 0 ha
  have hb : adj a n 0*(L 0-1)/2≤adj a n 0*L 0/2 := by
    linarith only [h0,show adj a n 0*(L 0-1)/2 =
      adj a n 0*L 0/2-adj a n 0/2 by ring]
  linarith only [h,hb]

lemma range_split (f : ℕ → ℝ) (a b : ℕ) :
    ∑ i ∈ range (a+b),f i =
      (∑ i ∈ range a,f i)+(∑ i ∈ range b,f (a+i)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

/-- Missing fine rows are zero. If there are missing rows then the
physical window starts at zero and the predecessor is also zero. -/
def predecessor (s : ℕ) (l : ℕ → ℕ) : ℝ :=
  if s=0 then 0 else (l (s-1):ℝ)

def state (s p : ℕ) (l : ℕ → ℕ) (j : ℕ) : ℝ :=
  if j≤p then predecessor s l else (l (s+(j-p-1)):ℝ)

lemma predecessor_nonneg (s : ℕ) (l : ℕ → ℕ) :
    0≤predecessor s l := by
  unfold predecessor
  split_ifs <;> positivity

lemma state_at (s p : ℕ) (l : ℕ → ℕ) (i : ℕ) :
    state s p l (p+i+1)=(l (s+i):ℝ) := by
  simp [state,show ¬ p+i+1≤p by omega,show p+i+1-p-1=i by omega]

lemma state_zero (s p : ℕ) (l : ℕ → ℕ) :
    state s p l 0=predecessor s l := by simp [state]

lemma window_before (m s p d : ℕ) (l : ℕ → ℕ) (j : ℕ) (hj : j<p) :
    windowExcess m s p d l j=0 := by simp [windowExcess,pad,hj]

lemma window_at (m s p d : ℕ) (l : ℕ → ℕ) (i : ℕ) (hi : i<d) :
    windowExcess m s p d l (p+i)=excessOf m m l (s+i) := by
  simp [windowExcess,pad,trim,show ¬ p+i<p by omega,hi]

theorem actual_window_step (m s p d : ℕ) (l : ℕ → ℕ)
    (hsp : s=0 ∨ p=0) (j : ℕ) (hj : j<p+d) :
    state s p l (j+1)≤state s p l j/2+1/2+(windowExcess m s p d l j:ℝ) := by
  by_cases hpad : j<p
  · have hs0 : s=0 := hsp.resolve_right (by omega)
    rw [window_before m s p d l j hpad]
    simp [state,predecessor,hs0,show j+1≤p by omega,show j≤p by omega]
  · let i := j-p
    have hj' : j=p+i := by dsimp [i]; omega
    have hi : i<d := by dsimp [i]; omega
    rw [hj',state_at,window_at m s p d l i hi]
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [show state s p l p=predecessor s l by simp [state]]
      cases s with
      | zero =>
        rw [actual_root_excess]
        simp [predecessor]
      | succ s =>
        simpa [predecessor,Nat.succ_eq_add_one] using actual_lag_step m l s
    | succ i =>
      have hs : state s p l (p+(i+1))=(l (s+i):ℝ) := by
        simpa only [Nat.add_assoc] using state_at s p l i
      rw [hs]
      simpa only [Nat.add_succ] using actual_lag_step m l (s+i)

def table (a b : ℚ) : List Row := (List.range 19).map (row a b)
def weight (a b : ℚ) (j : ℕ) : ℝ := ((row a b j).ac:ℝ)

lemma row_index (a b : ℚ) (j : ℕ) : (row a b j).j=j := rfl

lemma weight_nonneg (a b : ℚ) (j : ℕ) : 0≤weight a b j := by
  unfold weight
  exact_mod_cast (show 0≤(row a b j).ac by
    unfold row
    dsimp only
    exact le_max_left _ _)

lemma selected_table (a b : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4) :
    selected (table a b) cut=(List.range (cut+13)).map (row a b) := by
  interval_cases cut <;> rfl

private lemma fold_sum (xs : List ℚ) (q : ℚ) :
    xs.foldl (·+·) q=q+xs.sum := by
  induction xs generalizing q with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.sum_cons,ih]
    ring

lemma sumQ_sum (xs : List ℚ) : sumQ xs=xs.sum := by
  unfold sumQ
  rw [fold_sum,zero_add]

lemma sumQ_append (xs ys : List ℚ) : sumQ (xs++ys)=sumQ xs+sumQ ys := by
  simp only [sumQ_sum,List.sum_append]

lemma sumQ_range (g : ℕ → ℚ) (n : ℕ) :
    (sumQ ((List.range n).map g):ℝ)=∑ i ∈ range n,(g i:ℝ) := by
  rw [sumQ_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Rat.cast_add,ih,
      Finset.sum_range_succ]
    simp

/-- Exact semantics of the executable coeff, not an enclosure or
assumed match between scalar and analytic coefficients. -/
lemma coeff_range (a b : ℚ) (n j : ℕ) :
    (coeff ((List.range n).map (row a b)) (row a b j):ℝ)=
      adj (weight a b) n j := by
  unfold coeff adj
  induction n with
  | zero => simp [sumQ]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.filter_append,List.map_append,
      sumQ_append,Rat.cast_add,ih]
    by_cases hj : j≤n
    · rw [show n+1-j=(n-j)+1 by omega,Finset.sum_range_succ]
      simp [row_index,hj,sumQ_sum,weight,show j+(n-j)=n by omega]
    · rw [show n+1-j=n-j by omega]
      simp [row_index,hj,sumQ]

lemma C_uterms (a b : ℚ) (cut m j : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hj : j<cut+13) :
    C (uterms (table a b) cut m) j=adj (weight a b) (cut+13) j := by
  rw [←coeff_range]
  interval_cases cut <;> interval_cases j <;> rfl

lemma C_terms (a b U : ℚ) (cut j : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hj : j<cut+13) :
    C (terms (table a b) cut U) j=adj (weight a b) (cut+13) j := by
  rw [←coeff_range]
  interval_cases cut <;> interval_cases j <;> rfl

def prevWeight (a b : ℚ) (cut : ℕ) : ℝ :=
  (sumQ ((selected (table a b) cut).map (fun r => r.ac/(2:ℚ)^(r.j+1))):ℝ)

lemma prevWeight_eq (a b : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4) :
    prevWeight a b cut=adj (weight a b) (cut+13) 0/2 := by
  unfold prevWeight
  rw [selected_table a b cut hcut1 hcut4,List.map_map,sumQ_range]
  unfold adj
  simp only [Nat.sub_zero,zero_add,Function.comp_apply,row_index]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rw [pow_succ]
  unfold weight
  ring

lemma uinitial_eq (a b : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4) :
    (uinitial (table a b) cut:ℝ)=∑ j ∈ range (cut+13),weight a b j := by
  unfold uinitial
  rw [selected_table a b cut hcut1 hcut4,List.map_map,sumQ_range]
  rfl

def fineLoss (s : ℕ) (lam z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range s,lossCoeff lam z i*(l i:ℝ)

def coarseLoss (D s d : ℕ) (lam z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range (D-(s+d)),lossCoeff lam z (s+d+i)*(l (s+d+i):ℝ)

def fineResidual (a b : ℚ) (cut s : ℕ) (lam z : ℝ) (l : ℕ → ℕ) : ℝ :=
  fineLoss s lam z l+prevWeight a b cut*predecessor s l

theorem selected_loss_bound (m s p d : ℕ) (lam z : ℝ) (a b : ℚ)
    (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hrow : ∀ i<d,lossCoeff lam z (s+i)≤weight a b (p+i))
    (l : ℕ → ℕ) :
    (∑ i ∈ range d,lossCoeff lam z (s+i)*(l (s+i):ℝ))≤
      score (p+d) (adj (weight a b) (cut+13))
        (uinitial (table a b) cut:ℝ) (windowExcess m s p d l)+
      prevWeight a b cut*predecessor s l := by
  have hmid : (∑ i ∈ range d,lossCoeff lam z (s+i)*(l (s+i):ℝ))≤
      ∑ j ∈ range (p+d),weight a b j*state s p l (j+1) := by
    rw [range_split]
    have hzero : (∑ j ∈ range p,weight a b j*state s p l (j+1))=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hs0 := hsp.resolve_right (by omega)
      simp [state,predecessor,hs0,show j+1≤p by omega]
    rw [hzero,zero_add]
    apply Finset.sum_le_sum
    intro i hi
    rw [state_at]
    exact mul_le_mul_of_nonneg_right (hrow i (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)
  have had := adjoint_bound (weight a b) (state s p l)
    (fun i => (windowExcess m s p d l i:ℝ)) (p+d)
    (weight_nonneg a b) (fun j hj => actual_window_step m s p d l hsp j hj)
  rw [state_zero] at had
  unfold score
  rw [uinitial_eq a b cut hcut1 hcut4,prevWeight_eq a b cut hcut1 hcut4]
  rw [hlen] at hmid had ⊢
  calc
    _ ≤ _ := hmid
    _ ≤ _ := had
    _ = _ := by ring

/-- Literal hdom for the actual none-branch score. Only the deterministic
row coefficient enclosure remains, not a source path or moment bound.
Fine and coarse functions are explicit, and can be paid by #429/#431. -/
theorem actual_none_hdom (D m s p d : ℕ) (lam z : ℝ) (a b : ℚ)
    (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13) (hD : s+d≤D)
    (hrow : ∀ i<d,lossCoeff lam z (s+i)≤weight a b (p+i))
    (l : ℕ → ℕ) :
    scaledLoss D lam z l≤
      score (p+d) (C (uterms (table a b) cut m))
        (uinitial (table a b) cut:ℝ) (windowExcess m s p d l)+
      fineResidual a b cut s lam z l+coarseLoss D s d lam z l := by
  have hh := selected_loss_bound m s p d lam z a b cut hcut1 hcut4 hsp hlen hrow l
  have hC : (∑ j ∈ range (p+d),C (uterms (table a b) cut m) j*
      (windowExcess m s p d l j:ℝ))=
      ∑ j ∈ range (p+d),adj (weight a b) (cut+13) j*
        (windowExcess m s p d l j:ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [C_uterms a b cut m j hcut1 hcut4 (by
      have h := Finset.mem_range.mp hj
      omega)]
  have hpartition :
      (∑ i ∈ range D,lossCoeff lam z i*(l i:ℝ))=
        fineLoss s lam z l+
        (∑ i ∈ range d,lossCoeff lam z (s+i)*(l (s+i):ℝ))+
        coarseLoss D s d lam z l := by
    unfold fineLoss coarseLoss
    conv_lhs =>
      rw [show D=s+d+(D-(s+d)) by omega,range_split,
        range_split (fun i => lossCoeff lam z i*(l i:ℝ)) s d]
  rw [scaledLoss_eq_sum,hpartition]
  unfold fineResidual score at *
  rw [hC]
  linarith only [hh]

/-- Same literal score for the finite branch, after its own deterministic
coarse cap payment. This is the exact hdom needed by the finite endpoint;
there is no assumed carry/window dominance or coupling. -/
theorem actual_finite_hdom (D m s p d : ℕ) (lam z : ℝ) (a b U : ℚ)
    (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13) (hD : s+d≤D)
    (hrow : ∀ i<d,lossCoeff lam z (s+i)≤weight a b (p+i))
    (l : ℕ → ℕ)
    (hcoarse : coarseLoss D s d lam z l≤
      (1/10^8:ℝ)+(sumQ ((remainder (table a b) cut).map
        (fun r => up (r.ac*U/r.tl))):ℝ)) :
    scaledLoss D lam z l≤
      score (p+d) (C (terms (table a b) cut U))
        (initial (table a b) cut U:ℝ) (windowExcess m s p d l)+
      fineResidual a b cut s lam z l := by
  have hh := actual_none_hdom D m s p d lam z a b cut hcut1 hcut4 hsp hlen hD hrow l
  have hC : (∑ j ∈ range (p+d),C (terms (table a b) cut U) j*
      (windowExcess m s p d l j:ℝ))=
      ∑ j ∈ range (p+d),C (uterms (table a b) cut m) j*
        (windowExcess m s p d l j:ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j<cut+13 := by have h := Finset.mem_range.mp hj; omega
    rw [C_terms a b U cut j hcut1 hcut4 hj',C_uterms a b cut m j hcut1 hcut4 hj']
  unfold score at hh ⊢
  rw [hC]
  unfold initial uinitial at *
  push_cast
  linarith only [hh,hcoarse]

#print axioms centered_prefix
#print axioms actual_window_step
#print axioms coeff_range
#print axioms actual_none_hdom
#print axioms actual_finite_hdom

end
end Swarm.BBFM7.LiteralCarryAdjoint
