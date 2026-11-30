import Swarm.Contributions.BBFM7MarkedPosterior

open Polynomial Finset BinaryResearch BinaryShape

namespace Swarm.BBFM7.MarkedPosterior
noncomputable section

/-- Finite weighted prefix of a chain of masks. Index zero is omitted. -/
def weighted (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L : ℕ) : ℤ[X] :=
  ∑ i ∈ range L, C (w (i+1)) * P (i+1)

def markedMoment (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L : ℕ) : ℤ[X] :=
  ∑ i ∈ range L, C (((i+1:ℕ):ℤ)*w (i+1)) * P (i+1)

lemma weighted_coeff (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L t : ℕ) :
    (weighted P w L).coeff t =
      ∑ i ∈ range L, w (i+1) * (P (i+1)).coeff t := by
  simp only [weighted, finsetSum_coeff, coeff_C_mul]

lemma moment_coeff (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L t : ℕ) :
    (markedMoment P w L).coeff t =
      ∑ i ∈ range L, ((i+1:ℕ):ℤ)*w (i+1)*(P (i+1)).coeff t := by
  simp only [markedMoment, finsetSum_coeff, coeff_C_mul]

lemma weighted_nonneg (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L t : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hP : ∀ i j, 0 ≤ (P i).coeff j) :
    0 ≤ (weighted P w L).coeff t := by
  rw [weighted_coeff]
  exact sum_nonneg fun i _ => mul_nonneg (hw _) (hP _ _)

/-- The exact finite telescoping slack. Its increment is nonnegative
when the mark-prefix weights decrease. No LC premise is involved. -/
def momentSlack (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L : ℕ) : ℤ[X] :=
  (1+X)^2 * weighted P w L - (2*X)*markedMoment P w L -
    C ((L:ℤ)*w L)*((1+X^2)*P L)

lemma momentSlack_step (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L : ℕ)
    (h : (1+X)^2 * P (L+1) = (1+X^2)*P L) :
    momentSlack P w (L+1) = momentSlack P w L +
      C ((L:ℤ)*(w L-w (L+1)))*((1+X^2)*P L) := by
  calc
    _ = momentSlack P w L +
      C ((L:ℤ)*(w L-w (L+1)))*((1+X^2)*P L) -
      C ((L:ℤ)*w (L+1))*((1+X)^2*P (L+1)-(1+X^2)*P L) := by
        simp only [momentSlack, weighted, markedMoment, sum_range_succ,
          Nat.cast_succ, map_add, map_mul, map_sub, map_one]
        ring
    _ = _ := by rw [h,sub_self,mul_zero,sub_zero]

lemma even_pair_nonneg (t : ℕ) : 0 ≤ ((1+X^2 : ℤ[X])).coeff t := by
  simp only [coeff_add,coeff_one,coeff_X_pow]
  split_ifs <;> norm_num

theorem momentSlack_nonneg (P : ℕ → ℤ[X]) (w : ℕ → ℤ)
    (L : ℕ) (hstep : ∀ i < L, (1+X)^2 * P (i+1) = (1+X^2)*P i)
    (hw : ∀ i < L, w (i+1) ≤ w i)
    (hP : ∀ i t, 0 ≤ (P i).coeff t) (t : ℕ) :
    0 ≤ (momentSlack P w L).coeff t := by
  induction L with
  | zero => simp [momentSlack,weighted,markedMoment]
  | succ L ih =>
    have hh := ih (fun i hi => hstep i (by omega)) (fun i hi => hw i (by omega))
    rw [momentSlack_step P w L (hstep L (by omega)),coeff_add,coeff_C_mul]
    exact add_nonneg hh
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hw L (by omega))))
        (coeff_mul_nonneg _ _ even_pair_nonneg (hP L) t))

lemma twice_X_coeff (Q : ℤ[X]) (t : ℕ) :
    ((2*X : ℤ[X])*Q).coeff (t+1) = 2*Q.coeff t := by
  rw [show (2*X : ℤ[X])*Q = C (2:ℤ)*(X*Q) by simp; ring,
    coeff_C_mul,coeff_X_mul]

lemma double_binomial_coeff (Q : ℤ[X]) (t : ℕ) :
    ((1+X)^2*Q).coeff (t+1) =
      Q.coeff (t+1)+2*Q.coeff t+intCoeff Q ((t:ℤ)-1) := by
  rw [show (1+X)^2*Q=(1+X)*((1+X)*Q) by ring,
    ← intCoeff_nat ((1+X)*((1+X)*Q)) (t+1),
    intCoeff_one_add_X_mul,intCoeff_one_add_X_mul,
    show ((t+1:ℕ):ℤ)-1=(t:ℤ) by omega,
    intCoeff_one_add_X_mul,intCoeff_nat,intCoeff_nat]
  ring

/-- Mark count is paid by three adjacent coefficients of the weighted
kernel itself, rather than by a potentially unbounded mark-count cutoff. -/
theorem moment_bound (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L t : ℕ)
    (hstep : ∀ i < L, (1+X)^2 * P (i+1) = (1+X^2)*P i)
    (hw : ∀ i < L, w (i+1) ≤ w i) (hw0 : ∀ i, 0 ≤ w i)
    (hP : ∀ i t, 0 ≤ (P i).coeff t) :
    2*(markedMoment P w L).coeff t ≤
      (weighted P w L).coeff (t+1)+2*(weighted P w L).coeff t+
        intCoeff (weighted P w L) ((t:ℤ)-1) := by
  have hh := momentSlack_nonneg P w L hstep hw hP (t+1)
  have hr := mul_nonneg (mul_nonneg (show 0 ≤ (L:ℤ) by positivity) (hw0 L))
      (coeff_mul_nonneg _ _ even_pair_nonneg (hP L) (t+1))
  simp only [momentSlack,coeff_sub,coeff_C_mul,twice_X_coeff,
    double_binomial_coeff] at hh
  linarith only [hh,hr]

lemma mark_step (m i : ℕ) (hi : i < m) :
    (1+X)^2 * mark m (i+1) = (1+X^2)*mark m i := by
  unfold mark mask
  have he : 2*(m-i)=2*(m-(i+1))+2 := by omega
  rw [he,pow_add (1+X : ℤ[X]) (2*(m-(i+1))) 2,pow_succ (1+X^2 : ℤ[X]) i]
  ring

lemma mark_nonneg (m i t : ℕ) : 0 ≤ (mark m i).coeff t :=
  mask_nonneg _ _ _

lemma weighted_charge_eq (P : ℕ → ℤ[X]) (w : ℕ → ℤ) (L N t : ℕ) :
    charge N (weighted P w L) t =
      ∑ i ∈ range L, w (i+1)*charge N (P (i+1)) t := by
  unfold charge
  rw [weighted_coeff,weighted_coeff,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  ring

lemma weighted_previous_le (m L t : ℕ) (hL : L<m) (ht : t<m)
    (w : ℕ → ℤ) (hw : ∀ i, 0 ≤ w i) :
    intCoeff (weighted (mark m) w L) ((t:ℤ)-1) ≤
      (weighted (mark m) w L).coeff t := by
  cases t with
  | zero =>
    have h := weighted_nonneg (mark m) w L 0 hw (mark_nonneg m)
    simpa [intCoeff] using h
  | succ t =>
    rw [show ((t+1:ℕ):ℤ)-1=(t:ℤ) by omega,intCoeff_nat,
      weighted_coeff,weighted_coeff]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hh := mask_shape (2*(m-(i+1))) (i+1) (by omega)
    have hmono := hh.mono t (by omega)
    exact mul_le_mul_of_nonneg_left hmono (hw _)

lemma weighted_mark_charge (m L t : ℕ) (hL : L<m) (ht : t<m)
    (w : ℕ → ℤ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ charge (2*m) (weighted (mark m) w L) t ∧
      (2*(m:ℤ)-t-1)*charge (2*m) (weighted (mark m) w L) t ≤
        2*(2*(m:ℤ)-2*t-1)*(markedMoment (mark m) w L).coeff t := by
  rw [weighted_charge_eq,moment_coeff]
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (hw _)
      (mark_charge m (i+1) t (by omega) (by have := mem_range.mp hi; omega) ht).1
  · rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hh := mul_le_mul_of_nonneg_left
      (mark_charge m (i+1) t (by omega) (by omega) ht).2 (hw (i+1))
    calc
      _ = w (i+1)*((2*(m:ℤ)-t-1)*charge (2*m) (mark m (i+1)) t) := by ring
      _ ≤ w (i+1)*(2*((i+1:ℕ):ℤ)*(2*(m:ℤ)-2*t-1)*(mark m (i+1)).coeff t) := hh
      _ = _ := by ring

/-- Uniform signed adjacent-ratio bound for every monotone weighted
marked-pair prefix with at least one unmarked pair. The constant does
not depend on the number of marks or the weights. -/
theorem weighted_midpoint_charge (m L t : ℕ) (hL : L<m) (ht : t<m)
    (w : ℕ → ℤ) (hw : ∀ i, 0 ≤ w i) (hanti : ∀ i, w (i+1) ≤ w i) :
    0 ≤ charge (2*m) (weighted (mark m) w L) t ∧
      ((t:ℤ)+1)*charge (2*m) (weighted (mark m) w L) t ≤
        5*(2*(m:ℤ)-2*t-1)*(weighted (mark m) w L).coeff t := by
  let S := weighted (mark m) w L
  let T := markedMoment (mark m) w L
  let N : ℤ := 2*(m:ℤ)
  let v : ℤ := (t:ℤ)+1
  let u : ℤ := N-t-1
  let d : ℤ := N-2*t-1
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu : 0 < u := by dsimp [u,N]; omega
  have hd : 0 ≤ d := by dsimp [d,N]; omega
  have hs : 0 ≤ S.coeff t := weighted_nonneg _ _ _ _ hw (mark_nonneg m)
  obtain ⟨hc,hc'⟩ := weighted_mark_charge m L t hL ht w hw
  have hC : u*charge (2*m) S t ≤ 2*d*T.coeff t := hc'
  have hM : 2*T.coeff t ≤ S.coeff (t+1)+2*S.coeff t+intCoeff S ((t:ℤ)-1) :=
    moment_bound (mark m) w L t (fun i hi => mark_step m i (by omega))
      (fun i _ => hanti i) hw (mark_nonneg m)
  have hprev : intCoeff S ((t:ℤ)-1) ≤ S.coeff t :=
    weighted_previous_le m L t hL ht w hw
  have hnext : v*S.coeff (t+1) ≤ (N-t)*S.coeff t := by
    dsimp [v,N,S]
    unfold charge at hc
    push_cast at hc
    linarith only [hc]
  have hMv : v*(2*T.coeff t) ≤ (N+2*t+3)*S.coeff t := by
    calc
      _ ≤ v*(S.coeff (t+1)+2*S.coeff t+intCoeff S ((t:ℤ)-1)) :=
        mul_le_mul_of_nonneg_left hM hv
      _ ≤ v*S.coeff (t+1)+3*v*S.coeff t := by
        nlinarith only [mul_le_mul_of_nonneg_left hprev hv]
      _ ≤ (N-t)*S.coeff t+3*v*S.coeff t := by linarith only [hnext]
      _ = _ := by dsimp [v]; ring
  have hsize : N+2*t+3 ≤ 5*u := by dsimp [N,u]; omega
  have hfinal : u*(v*charge (2*m) S t) ≤ u*(5*d*S.coeff t) := calc
    _ = v*(u*charge (2*m) S t) := by ring
    _ ≤ v*(2*d*T.coeff t) := mul_le_mul_of_nonneg_left hC hv
    _ = d*(v*(2*T.coeff t)) := by ring
    _ ≤ d*((N+2*t+3)*S.coeff t) := mul_le_mul_of_nonneg_left hMv hd
    _ ≤ d*(5*u*S.coeff t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize hs) hd
    _ = _ := by ring
  exact ⟨hc,(mul_le_mul_iff_right₀ hu).mp hfinal⟩

end
end Swarm.BBFM7.MarkedPosterior

#print axioms Swarm.BBFM7.MarkedPosterior.moment_bound
#print axioms Swarm.BBFM7.MarkedPosterior.weighted_midpoint_charge
