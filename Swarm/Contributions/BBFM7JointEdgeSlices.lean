import Swarm.Contributions.BBFM7LiteralEdgeMoments
import Swarm.Contributions.BBFM7JointEdgeBudget

namespace Swarm.BBFM7.JointEdgeSlices

open Finset
open Swarm.BBFM7.LiteralEdgeMoments
open Swarm.BBFM7.JointEdgeBudget

set_option maxHeartbeats 2000000

def degree (k l : ℕ) : ℕ := k-1-2*l

def u (M k l s : ℕ) : ℚ :=
  ((k : ℚ)/gap k l)*((s : ℚ)/(M : ℚ) -
    (degree k l : ℚ)/(2*(M : ℚ)))

lemma gap_degree (k l : ℕ) (hl : 2*l+1 ≤ k) :
    gap k l = (degree k l : ℚ)+1 := by
  have he : degree k l+2*l+1=k := by unfold degree; omega
  have heq : (degree k l : ℚ)+2*(l : ℚ)+1=(k : ℚ) := by exact_mod_cast he
  unfold gap
  linarith

lemma degree_step (k l : ℕ) (hl : 2*l+1 ≤ k) :
    k-2*l=degree k l+1 ∧ k+1-2*l=degree k l+2 := by
  unfold degree
  omega

lemma gap_pos (k l : ℕ) (hl : 2*l+1 ≤ k) : 0 < gap k l := by
  rw [gap_degree k l hl]
  positivity

/-- Exact next coefficient on an occupied slice; zero-weight binomial
tails are not divided by their binomial coefficient. -/
theorem occupied_step (M k l s : ℕ) (hM : 0 < M) (hl : 2*l+1 ≤ k) :
    C (2*s) (degree k l+1) =
      C (2*s) (degree k l)*(2*(M : ℚ)/(k : ℚ))*u M k l s := by
  have hMq : 0 < (M : ℚ) := by exact_mod_cast hM
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hp := gap_pos k l hl
  have he := gap_degree k l hl
  by_cases hs : degree k l ≤ 2*s
  · have h := C_step (2*s) (degree k l) hs
    push_cast at h
    calc
      _ = C (2*s) (degree k l)*(2*(s : ℚ)-(degree k l : ℚ)) /
          ((degree k l : ℚ)+1) := by
        apply (eq_div_iff (show (degree k l : ℚ)+1 ≠ 0 by positivity)).2
        exact h
      _ = _ := by
        unfold u
        rw [he]
        field_simp [hMq.ne',hkq.ne'] <;> ring
  · rw [C_zero (2*s) (degree k l) (by omega),
        C_zero (2*s) (degree k l+1) (by omega)]
    ring

/-- Two-step bound for a binomial coefficient with all zero tails included. -/
lemma choose_two_bound (n r : ℕ) :
    C n (r+2) ≤ C n r *
      (((n : ℚ)-r)^2/(((r : ℚ)+1)*((r : ℚ)+2))) := by
  by_cases hr : r+1 ≤ n
  · have h1 := C_step n r (by omega)
    have h2' := C_step n (r+1) hr
    have h2 : C n (r+2)*((r : ℚ)+2) =
        C n (r+1)*((n : ℚ)-r-1) := by
      convert h2' using 1 <;> push_cast <;> ring
    have he : C n (r+2)*(((r : ℚ)+1)*((r : ℚ)+2)) =
        C n r*((n : ℚ)-r)*((n : ℚ)-r-1) := by
      calc
        _ = (C n (r+2)*((r : ℚ)+2))*((r : ℚ)+1) := by ring
        _ = (C n (r+1)*((r : ℚ)+1))*((n : ℚ)-r-1) := by
          rw [h2]
          ring
        _ = _ := by rw [h1]
    have hn : (r : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show r ≤ n by omega)
    have hnon : 0 ≤ C n r*((n : ℚ)-r) := mul_nonneg (C_nonneg _ _) (by linarith)
    apply (mul_le_mul_iff_left₀ (show 0 < ((r : ℚ)+1)*((r : ℚ)+2) by positivity)).mp
    calc
      _ ≤ C n r*((n : ℚ)-r)^2 := by rw [he]; nlinarith only [hnon]
      _ = _ := by field_simp <;> ring
  · rw [C_zero n (r+2) (by omega)]
    exact mul_nonneg (C_nonneg _ _) (by positivity)

/-- The joint forward ratio controls the next coefficient using its
second moment, rather than a separate error bound for three coefficients. -/
theorem occupied_two (M k l s : ℕ) (hM : 0 < M) (hl : 2*l+1 ≤ k) :
    C (2*s) (degree k l+2) ≤ C (2*s) (degree k l) *
      (2*(M : ℚ)/(k : ℚ))^2*((k : ℚ)/((k : ℚ)+1))*(u M k l s)^2 := by
  have hMq : 0 < (M : ℚ) := by exact_mod_cast hM
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hd : 0 < (degree k l : ℚ)+1 := by positivity
  have hg := gap_degree k l hl
  have hr : (degree k l : ℚ)+1 ≤ (k : ℚ) := by
    exact_mod_cast (show degree k l+1 ≤ k by unfold degree; omega)
  have hratio : ((degree k l : ℚ)+1)/((degree k l : ℚ)+2) ≤
      (k : ℚ)/((k : ℚ)+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hr]
  have h := choose_two_bound (2*s) (degree k l)
  push_cast at h
  calc
    _ ≤ C (2*s) (degree k l) *
        (((2*(s : ℚ)-(degree k l : ℚ))^2)/
          (((degree k l : ℚ)+1)*((degree k l : ℚ)+2))) := h
    _ = (C (2*s) (degree k l) *
        ((2*(s : ℚ)-(degree k l : ℚ))/((degree k l : ℚ)+1))^2) *
          (((degree k l : ℚ)+1)/((degree k l : ℚ)+2)) := by
        field_simp <;> ring
    _ ≤ (C (2*s) (degree k l) *
        ((2*(s : ℚ)-(degree k l : ℚ))/((degree k l : ℚ)+1))^2) *
          ((k : ℚ)/((k : ℚ)+1)) :=
      mul_le_mul_of_nonneg_left hratio (mul_nonneg (C_nonneg _ _) (sq_nonneg _))
    _ = _ := by
      unfold u
      rw [hg]
      field_simp [hMq.ne',hkq.ne'] <;> ring

def slice (H : ℕ → ℕ → ℚ) (M r l : ℕ) : ℚ :=
  ∑ s ∈ range (M+1), H s l*C (2*s) (r-2*l)

def coeff (H : ℕ → ℕ → ℚ) (M r : ℕ) : ℚ :=
  ∑ l ∈ range (r/2+1), slice H M r l

def joint (H : ℕ → ℕ → ℚ) (M k p : ℕ) : ℚ :=
  ∑ l ∈ range (count k), ∑ s ∈ range (M+1),
    H s l*C (2*s) (degree k l)*(u M k l s)^p

def error (H : ℕ → ℕ → ℚ) (M k : ℕ) : ℚ :=
  ∑ l ∈ range (count k), ∑ s ∈ range (M+1),
    H s l*C (2*s) (degree k l)*(u M k l s-1)^2

lemma slice_nonneg (H : ℕ → ℕ → ℚ) (hH : ∀ s l, 0 ≤ H s l)
    (M r l : ℕ) : 0 ≤ slice H M r l := by
  unfold slice
  exact sum_nonneg fun s _ => mul_nonneg (hH s l) (C_nonneg _ _)

lemma joint_zero (H : ℕ → ℕ → ℚ) (M k : ℕ) :
    joint H M k 0 = coeff H M (k-1) := by
  simp [joint, coeff, slice, degree, count]

/-- The correction at k+1 is exactly one new parity slice, both
when k is odd and when k is even. No support assumption is made. -/
theorem next_split (H : ℕ → ℕ → ℚ) (M k : ℕ) (hk : 1 ≤ k) :
    coeff H M (k+1) =
      (∑ l ∈ range (count k), slice H M (k+1) l) +
        slice H M (k+1) (count k) := by
  have he : (k+1)/2+1=count k+1 := by unfold count; omega
  unfold coeff
  rw [he,sum_range_succ]

/-- Summing the occupied one-step identity gives a lower bound for
the middle coefficient, with any newly appearing terms nonnegative. -/
theorem middle_bound (H : ℕ → ℕ → ℚ) (hH : ∀ s l, 0 ≤ H s l)
    (M k : ℕ) (hM : 0 < M) (hk : 1 ≤ k) :
    (2*(M : ℚ)/(k : ℚ))*joint H M k 1 ≤ coeff H M k := by
  have he : count k ≤ k/2+1 := by unfold count; omega
  calc
    _ = ∑ l ∈ range (count k), slice H M k l := by
      unfold joint
      rw [mul_sum]
      apply sum_congr rfl
      intro l hl
      have hl' : 2*l+1 ≤ k := by
        have h := mem_range.mp hl
        unfold count at h
        omega
      unfold slice
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [(degree_step k l hl').1, occupied_step M k l s hM hl', pow_one]
      ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono he)
      (fun l _ _ => slice_nonneg H hH M k l)

/-- Exact next-slice payment plus the occupied second moment. -/
theorem next_bound (H : ℕ → ℕ → ℚ) (hH : ∀ s l, 0 ≤ H s l)
    (M k : ℕ) (hM : 0 < M) (hk : 1 ≤ k) :
    coeff H M (k+1) ≤
      (2*(M : ℚ)/(k : ℚ))^2*((k : ℚ)/((k : ℚ)+1))*joint H M k 2 +
        slice H M (k+1) (count k) := by
  rw [next_split H M k hk]
  apply add_le_add_left
  unfold joint
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  have hl' : 2*l+1 ≤ k := by
    have h := mem_range.mp hl
    unfold count at h
    omega
  unfold slice
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  rw [(degree_step k l hl').2]
  calc
    _ ≤ H s l*(C (2*s) (degree k l) *
      (2*(M : ℚ)/(k : ℚ))^2*((k : ℚ)/((k : ℚ)+1))*(u M k l s)^2) :=
        mul_le_mul_of_nonneg_left (occupied_two M k l s hM hl') (hH s l)
    _ = _ := by ring

/-- The unnormalized variance is bounded by the second moment about
one, exactly as for a probability law, without division by its mass. -/
lemma error_identity (H : ℕ → ℕ → ℚ) (M k : ℕ) :
    error H M k = joint H M k 2-2*joint H M k 1+coeff H M (k-1) := by
  rw [← joint_zero H M k]
  unfold error joint
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  ring

theorem centered_payment (H : ℕ → ℕ → ℚ) (M k : ℕ) :
    coeff H M (k-1)*joint H M k 2-(joint H M k 1)^2 ≤
      coeff H M (k-1)*error H M k := by
  rw [error_identity]
  nlinarith only [sq_nonneg (coeff H M (k-1)-joint H M k 1)]

/-- Direct second-moment payment for the actual binomial leading law.
All terms of the new slice may be bounded by a constant T times the
literal monotone partition-count mass. -/
theorem slice_error_bound (M k l : ℕ) (hk : 1 ≤ k)
    (hl : 2*l+1 ≤ k) (hM : 4*(k+2)^2 ≤ M)
    (w H : ℕ → ℚ) (hw : ∀ s, 0 ≤ w s) (hwmono : Monotone w)
    (T : ℚ) (hT : 0 ≤ T) (hH : ∀ s ≤ M, H s ≤ T*w s) :
    (∑ s ∈ range (M+1),
      H s*C (2*s) (degree k l)*(u M k l s-1)^2) ≤
      T*leading w M (degree k l)*(scaledTerm k l/(k : ℚ)^2) := by
  let r := degree k l
  let h := gap k l
  let a : ℚ := 1/(8*(k : ℚ))
  let L := leading w M r
  let D : ℕ → ℚ := fun s => ((M : ℚ)-s)/(M : ℚ)
  let K : ℚ := (k : ℚ)/h
  let z : ℚ := 2*(l : ℚ)/(k : ℚ)
  let t : ℚ := (r : ℚ)/(2*(M : ℚ))
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hMq : 0 < (M : ℚ) := by
    have hMp : 0 < 4*(k+2)^2 := by positivity
    exact_mod_cast (hMp.trans_le hM)
  have hh : 0 < h := gap_pos k l hl
  have hhr : h=(r : ℚ)+1 := gap_degree k l hl
  have hrk : r ≤ k := by dsimp [r,degree]; omega
  have hrkq : (r : ℚ) ≤ (k : ℚ) := by exact_mod_cast hrk
  have hML : 4*((k : ℚ)+2)^2 ≤ (M : ℚ) := by exact_mod_cast hM
  have hkr : 4*(k : ℚ)*(r : ℚ) ≤ (M : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left hrkq (show 0 ≤ 4*(k : ℚ) by positivity)
    nlinarith only [h1,hML,hkq.le]
  have ht : t ≤ a := by
    dsimp [t,a]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hL : 0 ≤ L := leading_nonneg w hw M r
  have hrM : r ≤ 2*M := by
    have hq : (r : ℚ) ≤ 2*(M : ℚ) := by nlinarith only [hrkq,hML,hkq.le,sq_nonneg (k : ℚ)]
    exact_mod_cast hq
  have h1 : mom1 (mass w r) M/(M : ℚ) ≤ L/h := by
    apply (div_le_div_iff₀ hMq hh).2
    rw [hhr]
    have hx := first_bound w hw hwmono M r hrM
    dsimp [L]
    nlinarith only [hx]
  have h2 : mom2 (mass w r) M/(M : ℚ)^2 ≤ 2*L/(h*(h+1)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [hhr]
    have hx := second_bound w hw hwmono M r hrM
    dsimp [L]
    nlinarith only [hx]
  have hpoint : ∀ s ∈ range (M+1),
      (u M k l s-1)^2 ≤ K^2*(z^2+D s^2+2*a*D s+a^2) := by
    intro s hs
    have hsM : s ≤ M := by have := mem_range.mp hs; omega
    have hsMq : (s : ℚ) ≤ (M : ℚ) := by exact_mod_cast hsM
    have hD : 0 ≤ D s := by
      dsimp [D]
      exact div_nonneg (sub_nonneg.mpr hsMq) hMq.le
    have he : u M k l s-1=K*(z-(D s+t)) := by
      dsimp [u,K,z,D,t,h,r]
      have hp := gap_pos k l hl
      unfold gap
      unfold gap at hp
      field_simp [hMq.ne',hkq.ne',hp.ne'] <;> ring
    have hsquare : (z-(D s+t))^2 ≤ z^2+(D s+t)^2 := by
      nlinarith only [mul_nonneg hz (add_nonneg hD ht0)]
    have hshift : (D s+t)^2 ≤ (D s+a)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht)
        (show 0 ≤ 2*D s+t+a by linarith)]
    rw [he,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    nlinarith only [hsquare,hshift]
  have hsum :
      (∑ s ∈ range (M+1), mass w r s*(z^2+D s^2+2*a*D s+a^2)) =
        (z^2+a^2)*L+mom2 (mass w r) M/(M : ℚ)^2+
          2*a*(mom1 (mass w r) M/(M : ℚ)) := by
    dsimp [L,leading,psum,mom1,mom2,D]
    rw [mul_sum,Finset.sum_div,mul_sum,Finset.sum_div,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    field_simp [hMq.ne'] <;> ring
  have hsum' : (∑ s ∈ range (M+1), mass w r s*(z^2+D s^2+2*a*D s+a^2)) ≤
      L*(z^2+2/(h*(h+1))+2*a/h+a^2) := by
    rw [hsum]
    have hp := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*a by positivity)
    calc
      _ ≤ (z^2+a^2)*L+2*L/(h*(h+1))+2*a*(L/h) := by linarith only [h2,hp]
      _ = _ := by ring
  have hscalar : K^2*(z^2+2/(h*(h+1))+2*a/h+a^2) =
      scaledTerm k l/(k : ℚ)^2 := by
    dsimp [K,z,a,h,scaledTerm]
    have hp := gap_pos k l hl
    field_simp [hkq.ne',hp.ne',show gap k l+1 ≠ 0 by linarith] <;> ring
  calc
    _ ≤ ∑ s ∈ range (M+1), (T*mass w r s)*
        (K^2*(z^2+D s^2+2*a*D s+a^2)) := by
      apply sum_le_sum
      intro s hs
      have hsm : s ≤ M := by have := mem_range.mp hs; omega
      have hc := C_nonneg (2*s) r
      have hwm : 0 ≤ T*mass w r s := mul_nonneg hT (mass_nonneg w hw r s)
      have hdom : H s*C (2*s) r ≤ T*mass w r s := by
        unfold mass
        calc
          _ ≤ (T*w s)*C (2*s) r := mul_le_mul_of_nonneg_right (hH s hsm) hc
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right hdom (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hpoint s hs) hwm)
    _ = (T*K^2)*(∑ s ∈ range (M+1),
        mass w r s*(z^2+D s^2+2*a*D s+a^2)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ (T*K^2)*(L*(z^2+2/(h*(h+1))+2*a/h+a^2)) :=
      mul_le_mul_of_nonneg_left hsum' (mul_nonneg hT (sq_nonneg K))
    _ = T*L*(scaledTerm k l/(k : ℚ)^2) := by rw [← hscalar]; ring

/-- Instantiate the mathematical moment payment with the literal
partition counts; only the coefficientwise slice envelope is needed. -/
theorem literal_slice_error (M k l : ℕ) (hk : 1 ≤ k) (hl : 2*l+1 ≤ k)
    (hM : 4*(k+2)^2 ≤ M) (H : ℕ → ℚ)
    (hH : ∀ s ≤ M, H s ≤ (2*((M : ℚ)+1))^l*sourceWeight s) :
    (∑ s ∈ range (M+1),
      H s*C (2*s) (degree k l)*(u M k l s-1)^2) ≤
      (2*((M : ℚ)+1))^l*leading sourceWeight M (degree k l)*
        (scaledTerm k l/(k : ℚ)^2) :=
  slice_error_bound M k l hk hl hM sourceWeight H sourceWeight_nonneg
    sourceWeight_mono _ (by positivity) hH

end Swarm.BBFM7.JointEdgeSlices

#print axioms Swarm.BBFM7.JointEdgeSlices.occupied_two
#print axioms Swarm.BBFM7.JointEdgeSlices.literal_slice_error
