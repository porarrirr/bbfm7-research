import Swarm.Contributions.BBFM7FiniteCarryResidual
import Swarm.Contributions.BBFM7UnboundedSourceDeficit

/-! Deterministic source-window carry. The finite adjoint identity below
uses the actual excessOf recursion, not independent actual lags. In
particular the constant carry payment is sum(a)-c(0)/2, not sum(a).
The source split works also when the pivot has absent fine table rows. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ExactWindowCarry

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open ExcessDecoder FiniteCarryResidual SourceDeficitWindow
open ClippedGeometricLaw

noncomputable section

def adjoint (n : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range n, if i ≤ j then a j / (2:ℝ)^(j-i) else 0

lemma adjoint_nonneg (n : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (i : ℕ) :
    0 ≤ adjoint n a i := by
  unfold adjoint
  apply Finset.sum_nonneg
  intro j hj
  split
  · exact div_nonneg (ha j) (by positivity)
  · exact le_rfl

lemma adjoint_end (n : ℕ) (a : ℕ → ℝ) : adjoint n a n = 0 := by
  unfold adjoint
  apply Finset.sum_eq_zero
  intro j hj
  have h := mem_range.mp hj
  simp [show ¬ n ≤ j by omega]

lemma adjoint_step (n i : ℕ) (a : ℕ → ℝ) (hi : i < n) :
    adjoint n a i = a i + adjoint n a (i+1)/2 := by
  unfold adjoint
  have ht (j : ℕ) :
      (if i ≤ j then a j/(2:ℝ)^(j-i) else 0) =
        (if j=i then a j else 0) +
          (if i+1 ≤ j then a j/(2:ℝ)^(j-(i+1)) else 0)/2 := by
    by_cases he : j=i
    · subst j
      simp
    · by_cases hij : i < j
      · have hp : j-i=j-(i+1)+1 := by omega
        simp only [if_pos (Nat.le_of_lt hij), if_neg he,
          if_pos (show i+1 ≤ j by omega),hp,pow_succ,zero_add]
        rw [div_mul_eq_div_div]
      · simp [he, show ¬ i ≤ j by omega, show ¬ i+1 ≤ j by omega]
  rw [Finset.sum_congr rfl (fun j _ => ht j), Finset.sum_add_distrib,
    ← Finset.sum_div]
  have hs : (∑ j ∈ range n, if j=i then a j else 0) = a i := by
    simp [hi]
  rw [hs]

/-- Exact finite summation by parts. No limit or numerical estimate. -/
theorem adjoint_telescope (n : ℕ) (c x : ℕ → ℝ) :
    (∑ j ∈ range n, (c j-c (j+1)/2)*x (j+1)) =
      (∑ j ∈ range n, c j*(x (j+1)-x j/2)) +
        c 0*x 0/2-c n*x n/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

theorem weighted_carry (n : ℕ) (a x : ℕ → ℝ) (e : ℕ → ℕ)
    (ha : ∀ j, 0 ≤ a j)
    (hs : ∀ j < n, x (j+1) ≤ x j/2+1/2+(e j:ℝ)) :
    (∑ j ∈ range n, a j*x (j+1)) ≤
      (∑ j ∈ range n, a j)-adjoint n a 0/2 +
      (∑ j ∈ range n, adjoint n a j*(e j:ℝ))+
        adjoint n a 0*x 0/2 := by
  let c := adjoint n a
  have hc (j : ℕ) : 0≤c j := adjoint_nonneg n a ha j
  have hz : c n=0 := adjoint_end n a
  have hr (j : ℕ) (hj : j<n) : c j-c (j+1)/2=a j := by
    have h := adjoint_step n j a hj
    change c j=a j+c (j+1)/2 at h
    linarith only [h]
  have hL : (∑ j ∈ range n,(c j-c (j+1)/2)*x (j+1)) =
      ∑ j ∈ range n,a j*x (j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hr j (mem_range.mp hj)]
  have ht := adjoint_telescope n c x
  rw [hL,hz,zero_mul,zero_div,sub_zero] at ht
  have hL1 : (∑ j ∈ range n,(c j-c (j+1)/2)*1) =
      ∑ j ∈ range n,a j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hr j (mem_range.mp hj),mul_one]
  have hR1 : (∑ j ∈ range n,c j*(1-(1:ℝ)/2)) =
      ∑ j ∈ range n,c j/2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hconst := adjoint_telescope n c (fun _ => 1)
  change (∑ j ∈ range n,(c j-c (j+1)/2)*1) =
    (∑ j ∈ range n,c j*(1-(1:ℝ)/2))+c 0*1/2-c n*1/2 at hconst
  rw [hL1,hR1,hz] at hconst
  have hsum : (∑ j ∈ range n,c j*(x (j+1)-x j/2)) ≤
      ∑ j ∈ range n,(c j*(e j:ℝ)+c j/2) := by
    apply Finset.sum_le_sum
    intro j hj
    have hh : x (j+1)-x j/2 ≤ (e j:ℝ)+1/2 := by
      linarith only [hs j (mem_range.mp hj)]
    calc
      _ ≤ c j*((e j:ℝ)+1/2) := mul_le_mul_of_nonneg_left hh (hc j)
      _ = _ := by ring
  rw [Finset.sum_add_distrib] at hsum
  change (∑ j ∈ range n,a j*x (j+1)) ≤
    (∑ j ∈ range n,a j)-c 0/2+
    (∑ j ∈ range n,c j*(e j:ℝ))+c 0*x 0/2
  linarith only [ht,hconst,hsum]

/-- The actual carry is smaller by one half when the previous row
capacity is odd. This uses integer division, not an approximation of
the actual lag by an independent geometric. -/
theorem actual_lag_step_parity (m : ℕ) (l : ℕ → ℕ) (i : ℕ)
    (hcap : l i ≤ levelRow i m) :
    (l (i+1):ℝ) ≤ (l i:ℝ)/2+
      (1-((levelRow i m%2:ℕ):ℝ))/2+
      (excessOf m m l (i+1):ℝ) := by
  have h := excessOf_succ_formula m m l i
  have hrow : levelRow (i+1) m=levelRow i m/2 := by
    induction i generalizing m with
    | zero => rfl
    | succ i ih => exact ih (m/2)
  rw [hrow] at h
  have hn : 2*l (i+1)+levelRow i m%2 ≤
      l i+1+2*excessOf m m l (i+1) := by omega
  have hr : (2:ℝ)*(l (i+1):ℝ)+((levelRow i m%2:ℕ):ℝ) ≤
      (l i:ℝ)+1+2*(excessOf m m l (i+1):ℝ) := by exact_mod_cast hn
  linarith only [hr]

def previous (s : ℕ) (l : ℕ → ℕ) : ℝ :=
  if s=0 then 0 else (l (s-1):ℝ)

def state (s p : ℕ) (l : ℕ → ℕ) : ℕ → ℝ
  | 0 => previous s l
  | j+1 => if j<p then 0 else (l (s+(j-p)):ℝ)

lemma state_nonneg (s p : ℕ) (l : ℕ → ℕ) (j : ℕ) : 0≤state s p l j := by
  cases j with
  | zero => unfold state previous; split <;> positivity
  | succ j => unfold state; split <;> positivity

lemma window_present (m s p d : ℕ) (l : ℕ → ℕ) (j : ℕ)
    (hp : p≤j) (hj : j<p+d) :
    windowExcess m s p d l j=excessOf m m l (s+(j-p)) := by
  unfold windowExcess pad trim
  simp [not_lt.mpr hp,show j-p<d by omega]

lemma state_prev (s p : ℕ) (l : ℕ → ℕ) (j : ℕ)
    (hsp : s=0 ∨ p=0) (hp : p≤j) (hi : 0<s+(j-p)) :
    state s p l j=(l (s+(j-p)-1):ℝ) := by
  cases j with
  | zero =>
    have hp0 : p=0 := by omega
    have hs : s≠0 := by omega
    simp [state,previous,hp0,hs]
  | succ j =>
    have hp' : p≤j := by rcases hsp with h|h <;> omega
    have he : s+(j+1-p)-1=s+(j-p) := by omega
    simp [state,not_lt.mpr hp',he]

/-- Includes root, absent padded rows, and a nonzero physical predecessor.
The recurrence is valid even on an unsupported lag sequence because
excessOf uses saturated subtraction. -/
theorem actual_window_step (m s p d : ℕ) (l : ℕ → ℕ)
    (hsp : s=0 ∨ p=0) (j : ℕ) (hj : j<p+d) :
    state s p l (j+1) ≤ state s p l j/2+1/2+
      (windowExcess m s p d l j:ℝ) := by
  have hn := state_nonneg s p l j
  by_cases hp : j<p
  · simp only [state,if_pos hp]
    linarith only [hn, Nat.cast_nonneg (α := ℝ) (windowExcess m s p d l j)]
  · have hp' : p≤j := by omega
    rw [window_present m s p d l j hp' hj]
    simp only [state,if_neg hp]
    let i := s+(j-p)
    change (l i:ℝ) ≤ state s p l j/2+1/2+(excessOf m m l i:ℝ)
    by_cases hi : i=0
    · rw [hi,actual_root_excess]
      linarith only [hn]
    · have hip : 0<s+(j-p) := by dsimp [i] at hi; omega
      have hprev := state_prev s p l j hsp hp' hip
      change state s p l j=(l (i-1):ℝ) at hprev
      rw [hprev]
      have hstep := actual_lag_step m l (i-1)
      have he : i-1+1=i := by omega
      rw [he] at hstep
      exact hstep

lemma split_sum (f : ℕ → ℝ) (a b : ℕ) :
    (∑ i ∈ range (a+b), f i) =
      (∑ i ∈ range a, f i)+(∑ i ∈ range b, f (a+i)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

lemma padded_sum (a : ℕ → ℝ) (s p d : ℕ) (l : ℕ → ℕ) :
    (∑ j ∈ range (p+d),a j*state s p l (j+1)) =
      ∑ i ∈ range d,a (p+i)*(l (s+i):ℝ) := by
  rw [split_sum]
  have hzero : (∑ j ∈ range p,a j*state s p l (j+1))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [state,mem_range.mp hj]
  rw [hzero,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have h : ¬ p+i<p := by omega
  have he : p+i-p=i := by omega
  simp [state,h,he]

def fineResidual (s n : ℕ) (a : ℕ → ℝ) (lam z : ℝ)
    (l : ℕ → ℕ) : ℝ :=
  (∑ i ∈ range s,lossCoeff lam z i*(l i:ℝ))+
    (adjoint n a 0/2)*previous s l

def coarseResidual (D s d : ℕ) (lam z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range (D-(s+d)),lossCoeff lam z (s+d+i)*(l (s+d+i):ℝ)

lemma fineResidual_nonneg (s n : ℕ) (a : ℕ → ℝ) (lam z : ℝ)
    (hl : 0≤lam) (hz : 0<z) (hz1 : z≤1) (ha : ∀ j,0≤a j) (l : ℕ → ℕ) :
    0≤fineResidual s n a lam z l := by
  unfold fineResidual
  apply add_nonneg
  · exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (lossCoeff_nonneg lam z hl hz hz1 i) (Nat.cast_nonneg _))
  · exact mul_nonneg (div_nonneg (adjoint_nonneg n a ha 0) (by norm_num))
      (state_nonneg s 0 l 0)

lemma coarseResidual_nonneg (D s d : ℕ) (lam z : ℝ)
    (hl : 0≤lam) (hz : 0<z) (hz1 : z≤1) (l : ℕ → ℕ) :
    0≤coarseResidual D s d lam z l := by
  unfold coarseResidual
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (lossCoeff_nonneg lam z hl hz hz1 _) (Nat.cast_nonneg _))

/-- The source hdom inequality, with the actual windowExcess and
the exact finite physical complement. No stochastic domination,
support hypothesis, moment hypothesis, or independent lag is used.
Only the deterministic enclosure of the selected row's loss coefficient
is needed. The stronger constant also retains the nonnegative saving
adjoint(0)/2. -/
theorem literal_scaledLoss_window (D m s p d : ℕ) (lam z : ℝ)
    (a : ℕ → ℝ) (ha : ∀ j,0≤a j)
    (hsp : s=0 ∨ p=0) (hD : s+d≤D)
    (hrow : ∀ i<d,lossCoeff lam z (s+i)≤a (p+i))
    (l : ℕ → ℕ) :
    scaledLoss D lam z l ≤
      score (p+d) (adjoint (p+d) a)
        ((∑ j ∈ range (p+d),a j)-adjoint (p+d) a 0/2)
        (windowExcess m s p d l)+
      fineResidual s (p+d) a lam z l+coarseResidual D s d lam z l := by
  have hc := weighted_carry (p+d) a (state s p l) (windowExcess m s p d l)
    ha (actual_window_step m s p d l hsp)
  rw [padded_sum] at hc
  have hrowSum : (∑ i ∈ range d,lossCoeff lam z (s+i)*(l (s+i):ℝ)) ≤
      ∑ i ∈ range d,a (p+i)*(l (s+i):ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hrow i (mem_range.mp hi)) (Nat.cast_nonneg _)
  have hwhole : s+d+(D-(s+d))=D := by omega
  have hsplit : scaledLoss D lam z l =
      (∑ i ∈ range s,lossCoeff lam z i*(l i:ℝ))+
      (∑ i ∈ range d,lossCoeff lam z (s+i)*(l (s+i):ℝ))+
      coarseResidual D s d lam z l := by
    rw [scaledLoss_eq_sum]
    conv_lhs => rw [← hwhole]
    rw [split_sum,split_sum] <;> rfl
  rw [hsplit]
  unfold score fineResidual
  change _ ≤ _ + ((∑ i ∈ range s,lossCoeff lam z i*(l i:ℝ))+
      adjoint (p+d) a 0/2*state s p l 0)+_
  have hprod : adjoint (p+d) a 0*state s p l 0/2 =
      adjoint (p+d) a 0/2*state s p l 0 := by ring
  rw [hprod] at hc
  linarith only [hc,hrowSum]

#print axioms actual_lag_step_parity
#print axioms weighted_carry
#print axioms literal_scaledLoss_window

end
end Swarm.BBFM7.ExactWindowCarry
