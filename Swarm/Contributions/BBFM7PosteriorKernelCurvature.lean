import Swarm.Contributions.BBFM7MarkedPairSource
import BBFM.Binary.LogConcavity.PowerConcavityPolynomial

/-!
An all-index estimate for the outer marked-pair kernels, with arbitrary
nonnegative lower-block weights at a fixed lower coefficient index.
The subsequent mixture over lower coefficient indices is NOT asserted.
-/
open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.MarkedPairs

namespace Swarm.BBFM7.PosteriorKernelCurvature

set_option maxHeartbeats 0

/-- A division-free estimate for the two signed binomial-relative slopes. -/
theorem envelope_budget (n t S x y : ℤ)
    (hn : 100 ≤ n) (ht : 1 ≤ t) (hhalf : 2*t ≤ n) (hS : 0 ≤ S)
    (hxU : (n-t-1)*x ≤ (n+t+1)*S)
    (hyU : (t+2)*y ≤ (n+t+2)*S)
    (hxL : (n-t+2)*(-x) ≤ (2*n+2-t)*S)
    (hyL : (t-1)*(-y) ≤ (2*n+1-t)*S)
    (hsmall : 4*t ≤ n → 0 ≤ x) :
    2*x*y ≤ n*S^2 := by
  have hnn : 0 ≤ n*S^2 := mul_nonneg (by omega) (sq_nonneg _)
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · by_cases h10 : t ≤ 10
      · have hL0 : 4*(n+t+1) ≤ 5*(n-t-1) := by omega
        have hL1 := mul_le_mul_of_nonneg_right hL0 hS
        have hL2 : (4*x)*(n-t-1) ≤ (5*S)*(n-t-1) := by
          nlinarith only [hxU,hL1]
        have hL := (mul_le_mul_iff_right₀ (show 0 < n-t-1 by omega)).mp hL2
        have hR0 : 5*(n+t+2) ≤ (2*n)*(t+2) := by
          have hp := mul_nonneg (show 0 ≤ 2*n by omega) (show 0 ≤ t-1 by omega)
          nlinarith only [hp,hn,h10]
        have hR1 := mul_le_mul_of_nonneg_right hR0 hS
        have hR2 : (5*y)*(t+2) ≤ (2*n*S)*(t+2) := by
          nlinarith only [hyU,hR1]
        have hR := (mul_le_mul_iff_right₀ (show 0 < t+2 by omega)).mp hR2
        have hp := mul_le_mul hL hR (show 0 ≤ 5*y by omega) (show 0 ≤ 5*S by omega)
        nlinarith only [hp]
      · have hL0 : 2*(n+t+1) ≤ 7*(n-t-1) := by omega
        have hL1 := mul_le_mul_of_nonneg_right hL0 hS
        have hL2 : (2*x)*(n-t-1) ≤ (7*S)*(n-t-1) := by
          nlinarith only [hxU,hL1]
        have hL := (mul_le_mul_iff_right₀ (show 0 < n-t-1 by omega)).mp hL2
        have hR0 : 7*(n+t+2) ≤ n*(t+2) := by
          have hp := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ t-11 by omega)
          nlinarith only [hp,hn,hhalf]
        have hR1 := mul_le_mul_of_nonneg_right hR0 hS
        have hR2 : (7*y)*(t+2) ≤ (n*S)*(t+2) := by
          nlinarith only [hyU,hR1]
        have hR := (mul_le_mul_iff_right₀ (show 0 < t+2 by omega)).mp hR2
        have hp := mul_le_mul hL hR (show 0 ≤ 7*y by omega) (show 0 ≤ 7*S by omega)
        nlinarith only [hp]
    · have hp := mul_nonpos_of_nonneg_of_nonpos hx (by omega : y ≤ 0)
      nlinarith only [hp,hnn]
  · by_cases hy : 0 ≤ y
    · have hp := mul_nonpos_of_nonpos_of_nonneg (by omega : x ≤ 0) hy
      nlinarith only [hp,hnn]
    · have ht4 : n < 4*t := by
        by_contra! h
        exact hx (hsmall h)
      have hL0 : 2*n+2-t ≤ 4*(n-t+2) := by omega
      have hL1 := mul_le_mul_of_nonneg_right hL0 hS
      have hL2 : (-x)*(n-t+2) ≤ (4*S)*(n-t+2) := by
        nlinarith only [hxL,hL1]
      have hL := (mul_le_mul_iff_right₀ (show 0 < n-t+2 by omega)).mp hL2
      have hR0 : 2*n+1-t ≤ 9*(t-1) := by omega
      have hR1 := mul_le_mul_of_nonneg_right hR0 hS
      have hR2 : (-y)*(t-1) ≤ (9*S)*(t-1) := by
        nlinarith only [hyL,hR1]
      have hR := (mul_le_mul_iff_right₀ (show 0 < t-1 by omega)).mp hR2
      have hp := mul_le_mul hL hR (show 0 ≤ -y by omega) (show 0 ≤ 4*S by omega)
      have hmargin := mul_nonneg (show 0 ≤ n-72 by omega) (sq_nonneg S)
      nlinarith only [hp,hmargin]

/-- Five consecutive coefficients of a degree n-2 paired kernel.
The sparse factor Y=1+X² is restored before the comparison with the
degree n binomial. The estimate includes the zero-padded left boundary. -/
theorem filled_kernel_budget (n t a b c d e : ℤ)
    (hn : 100 ≤ n) (ht : 1 ≤ t) (hhalf : 2*t ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (haL : (n-t+1)*a ≤ (t-1)*b)
    (haU : (t-2)*b ≤ (n-t+2)*a)
    (hbL : (n-t)*b ≤ t*c)
    (hbU : (t-1)*c ≤ (n-t+1)*b)
    (hcL : (n-t-1)*c ≤ (t+1)*d)
    (hcU : t*d ≤ (n-t)*c)
    (hdL : (n-t-2)*d ≤ (t+2)*e)
    (hdU : (t+1)*e ≤ (n-t-1)*d) :
    2*((n+1-t)*(a+c)-t*(b+d))*
      ((n-t)*(b+d)-(t+1)*(c+e)) ≤ n*(b+d)^2 := by
  let S := b+d
  let x := (n+1-t)*(a+c)-t*S
  let y := (n-t)*S-(t+1)*(c+e)
  change 2*x*y ≤ n*S^2
  have hS : 0 ≤ S := add_nonneg hb hd
  have hleft : (n-t-1)*(a+c) ≤ (t+1)*S := by
    dsimp [S]
    nlinarith only [haL,hcL,ha,hb]
  have hright : (n-t-2)*S ≤ (t+2)*(c+e) := by
    dsimp [S]
    nlinarith only [hbL,hdL,hb,hc]
  have hleft' : (t-2)*S ≤ (n-t+2)*(a+c) := by
    dsimp [S]
    nlinarith only [haU,hcU,hc,hd]
  have hright' : (t-1)*(c+e) ≤ (n-t+1)*S := by
    dsimp [S]
    nlinarith only [hbU,hdU,hd,he]
  apply envelope_budget n t S x y hn ht hhalf hS
  · have h := mul_le_mul_of_nonneg_left hleft (show 0 ≤ n+1-t by omega)
    dsimp [x]
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_left hright (show 0 ≤ t+1 by omega)
    dsimp [y]
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_left hleft' (show 0 ≤ n+1-t by omega)
    dsimp [x]
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_left hright' (show 0 ≤ t+1 by omega)
    dsimp [y]
    nlinarith only [h]
  · intro ht4
    have hcb0 := mul_nonneg (show 0 ≤ n-4*t by omega) hb
    have hcb1 : (3*b)*t ≤ c*t := by nlinarith only [hbL,hcb0]
    have hcb := (mul_le_mul_iff_right₀ (show 0 < t by omega)).mp hcb1
    have hab0 := mul_nonneg (show 0 ≤ n-2*t+2 by omega) hb
    have hab1 : a*(n-t+1) ≤ b*(n-t+1) := by
      nlinarith only [haL,hab0]
    have hab := (mul_le_mul_iff_right₀ (show 0 < n-t+1 by omega)).mp hab1
    dsimp [x,S]
    nlinarith only [hcU,haU,hcb,hab]

/-- Reflection gives the same budget over the entire open support,
not just the lower half. No polynomial symmetry hypothesis is required. -/
theorem filled_kernel_budget_full (n t a b c d e : ℤ)
    (hn : 100 ≤ n) (ht : 1 ≤ t) (htop : t < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (haL : (n-t+1)*a ≤ (t-1)*b)
    (haU : (t-2)*b ≤ (n-t+2)*a)
    (hbL : (n-t)*b ≤ t*c)
    (hbU : (t-1)*c ≤ (n-t+1)*b)
    (hcL : (n-t-1)*c ≤ (t+1)*d)
    (hcU : t*d ≤ (n-t)*c)
    (hdL : (n-t-2)*d ≤ (t+2)*e)
    (hdU : (t+1)*e ≤ (n-t-1)*d) :
    2*((n+1-t)*(a+c)-t*(b+d))*
      ((n-t)*(b+d)-(t+1)*(c+e)) ≤ n*(b+d)^2 := by
  by_cases hhalf : 2*t ≤ n
  · exact filled_kernel_budget n t a b c d e hn ht hhalf ha hb hc hd he
      haL haU hbL hbU hcL hcU hdL hdU
  · have h := filled_kernel_budget n (n-t) e d c b a hn (by omega) (by omega)
      he hd hc hb ha
      (by nlinarith only [hdU])
      (by nlinarith only [hdL])
      (by nlinarith only [hcU])
      (by nlinarith only [hcL])
      (by nlinarith only [hbU])
      (by nlinarith only [hbL])
      (by nlinarith only [haU])
      (by nlinarith only [haL])
    nlinarith only [h]

/-- Remove the two binomial denominators by exact identities. The
output is strictly stronger (factor n/(n+1)) than the terminal
mixed-slope inequality for this conditional slice. -/
theorem binomial_budget (n t a b c u v w : ℤ)
    (hn : 100 ≤ n) (ht : 1 ≤ t) (htop : t < n)
    (hl : (n+1-t)*u=t*v) (hr : (t+1)*w=(n-t)*v)
    (h : 2*((n+1-t)*a-t*b)*((n-t)*b-(t+1)*c) ≤ n*b^2) :
    2*(n+1)*(a*v-u*b)*(w*b-c*v) ≤ n*b^2*(v^2-u*w) := by
  let D := (n+1-t)*(t+1)
  have hD : 0 < D := mul_pos (by omega) (by omega)
  have hL : (n+1-t)*(a*v-u*b)=v*((n+1-t)*a-t*b) := by
    linear_combination -b*hl
  have hR : (t+1)*(w*b-c*v)=v*((n-t)*b-(t+1)*c) := by
    linear_combination b*hr
  have hprod : D*(u*w)=t*(n-t)*v^2 := by
    calc
      _ = ((n+1-t)*u)*((t+1)*w) := by dsimp [D]; ring
      _ = _ := by rw [hl,hr]; ring
  have hdisc : D*(v^2-u*w)=(n+1)*v^2 := by
    calc
      _ = D*v^2-D*(u*w) := by ring
      _ = _ := by rw [hprod]; dsimp [D]; ring
  have hs : 0 ≤ (n+1)*v^2 := mul_nonneg (by omega) (sq_nonneg _)
  have hmul :
      (2*(n+1)*(a*v-u*b)*(w*b-c*v))*D ≤ (n*b^2*(v^2-u*w))*D := by
    calc
      _ = (2*(n+1))*((n+1-t)*(a*v-u*b))*((t+1)*(w*b-c*v)) := by
        dsimp [D]; ring
      _ = ((n+1)*v^2)*(2*((n+1-t)*a-t*b)*((n-t)*b-(t+1)*c)) := by
        rw [hL,hR]; ring
      _ ≤ ((n+1)*v^2)*(n*b^2) := mul_le_mul_of_nonneg_left h hs
      _ = _ := by rw [← hdisc]; ring
  exact (mul_le_mul_iff_right₀ hD).mp hmul

/-- The conditional geometric kernel with exactly the lower block
weights of the original numerator. Only the outer polynomial
variable is retained. -/
noncomputable def sliceCore (m u : ℕ) : ℤ[X] :=
  ∑ r ∈ range (m/2+1), if 2*r<m then
    C ((sourceBlock (m/2) r).coeff u)*kernel (2*r) (m-1-2*r) else 0

lemma sliceCore_coeff (m u k : ℕ) :
    (sliceCore m u).coeff k =
      ∑ r ∈ range (m/2+1), if 2*r<m then
        (sourceBlock (m/2) r).coeff u*(kernel (2*r) (m-1-2*r)).coeff k else 0 := by
  unfold sliceCore
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro r hr
  split_ifs <;> simp [coeff_C_mul]

lemma sliceCore_nonneg (m u k : ℕ) : 0 ≤ (sliceCore m u).coeff k := by
  rw [sliceCore_coeff]
  apply sum_nonneg
  intro r hr
  split_ifs
  · exact mul_nonneg (sourceBlock_nonneg _ _ _) (kernel_nonneg _ _ _)
  · simp

lemma sliceCore_sandwich_nat (m u k : ℕ) (hm : 1 ≤ m) :
    (2*(m:ℤ)-2-(k:ℤ))*(sliceCore m u).coeff k ≤
      ((k:ℤ)+2)*(sliceCore m u).coeff (k+1) ∧
    ((k:ℤ)+1)*(sliceCore m u).coeff (k+1) ≤
      (2*(m:ℤ)-1-(k:ℤ))*(sliceCore m u).coeff k := by
  constructor
  · rw [sliceCore_coeff,sliceCore_coeff,Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro r hr
    by_cases h : 2*r<m
    · simp only [if_pos h]
      have hs := (kernel_ratio_sandwich (2*r) (m-1-2*r) k).1
      have he : ((2*r:ℕ):ℤ)+((m-1-2*r:ℕ):ℤ)=(m:ℤ)-1 := by omega
      rw [he] at hs
      have hh := mul_le_mul_of_nonneg_left hs (sourceBlock_nonneg (m/2) r u)
      nlinarith only [hh]
    · simp [h]
  · rw [sliceCore_coeff,sliceCore_coeff,Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro r hr
    by_cases h : 2*r<m
    · simp only [if_pos h]
      have hs := (kernel_ratio_sandwich (2*r) (m-1-2*r) k).2
      have he : ((2*r:ℕ):ℤ)+((m-1-2*r:ℕ):ℤ)=(m:ℤ)-1 := by omega
      rw [he] at hs
      have hh := mul_le_mul_of_nonneg_left hs (sourceBlock_nonneg (m/2) r u)
      nlinarith only [hh]
    · simp [h]

lemma sliceCore_sandwich (m u : ℕ) (hm : 1 ≤ m) (z : ℤ) :
    (2*(m:ℤ)-2-z)*intCoeff (sliceCore m u) z ≤
      (z+2)*intCoeff (sliceCore m u) (z+1) ∧
    (z+1)*intCoeff (sliceCore m u) (z+1) ≤
      (2*(m:ℤ)-1-z)*intCoeff (sliceCore m u) z := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    rw [show (z:ℤ)+1=((z+1:ℕ):ℤ) by omega, intCoeff_nat,intCoeff_nat]
    simpa only [Nat.cast_add,Nat.cast_one] using sliceCore_sandwich_nat m u z hm
  · by_cases hz1 : z = -1
    · subst z
      have h0 : intCoeff (sliceCore m u) (-1)=0 := by norm_num [intCoeff]
      have h1 : intCoeff (sliceCore m u) ((-1:ℤ)+1)=(sliceCore m u).coeff 0 := by
        norm_num [intCoeff]
      rw [h0,h1]
      constructor <;> nlinarith only [sliceCore_nonneg m u 0]
    · have hz2 : ¬ 0 ≤ z+1 := by omega
      simp [intCoeff,hz,hz2]

noncomputable def sliceA (m u : ℕ) (z : ℤ) : ℤ :=
  intCoeff (sliceCore m u) z+intCoeff (sliceCore m u) (z-2)

noncomputable def sliceB (m u k : ℕ) : ℤ :=
  (numB m).coeff u*((2*m).choose k:ℤ)

private lemma choose_left (N t : ℕ) (ht : 1 ≤ t) (hN : t ≤ N) :
    ((N:ℤ)+1-(t:ℤ))*(N.choose (t-1):ℤ)=(t:ℤ)*(N.choose t:ℤ) := by
  have h : (N.choose ((t-1)+1):ℤ)*(((t-1)+1:ℕ):ℤ) =
      (N.choose (t-1):ℤ)*((N-(t-1):ℕ):ℤ) := by
    exact_mod_cast (Nat.choose_succ_right_eq N (t-1))
  rw [Nat.sub_add_cancel ht,Nat.cast_sub (show t-1≤N by omega),Nat.cast_sub ht] at h
  push_cast at h
  nlinarith only [h]

private lemma choose_right (N t : ℕ) (hN : t ≤ N) :
    ((t:ℤ)+1)*(N.choose (t+1):ℤ)=((N:ℤ)-(t:ℤ))*(N.choose t:ℤ) := by
  have h : (N.choose (t+1):ℤ)*((t+1:ℕ):ℤ) =
      (N.choose t:ℤ)*((N-t:ℕ):ℤ) := by exact_mod_cast (Nat.choose_succ_right_eq N t)
  rw [Nat.cast_sub hN] at h
  push_cast at h
  nlinarith only [h]

/-- The literal lower-coefficient slice of the two-level recurrence
satisfies the mixed-slope inequality with uniform slack, for every
m≥50, every lower coefficient u, and every outer interior index t.
No log-concavity assumption on the lower blocks is used. -/
theorem source_slice_budget (m u t : ℕ) (hm : 50 ≤ m) (ht : 1 ≤ t) (htop : t < 2*m) :
    2*(2*(m:ℤ)+1)*
      (sliceA m u ((t:ℤ)-1)*sliceB m u t-sliceB m u (t-1)*sliceA m u t)*
      (sliceB m u (t+1)*sliceA m u t-sliceA m u ((t:ℤ)+1)*sliceB m u t) ≤
    2*(m:ℤ)*(sliceA m u t)^2*
      ((sliceB m u t)^2-sliceB m u (t-1)*sliceB m u (t+1)) := by
  apply binomial_budget (2*(m:ℤ)) (t:ℤ) _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · unfold sliceB
    have h := choose_left (2*m) t ht (by omega)
    push_cast at h
    linear_combination (numB m).coeff u*h
  · unfold sliceB
    have h := choose_right (2*m) t (by omega)
    push_cast at h
    linear_combination (numB m).coeff u*h
  · let f := intCoeff (sliceCore m u)
    have hf : ∀ z, 0 ≤ f z := intCoeff_nonneg _ (sliceCore_nonneg m u)
    have h0 := sliceCore_sandwich m u (by omega) ((t:ℤ)-3)
    have h1 := sliceCore_sandwich m u (by omega) ((t:ℤ)-2)
    have h2 := sliceCore_sandwich m u (by omega) ((t:ℤ)-1)
    have h3 := sliceCore_sandwich m u (by omega) (t:ℤ)
    rw [show (t:ℤ)-3+1=(t:ℤ)-2 by ring] at h0
    rw [show (t:ℤ)-2+1=(t:ℤ)-1 by ring] at h1
    rw [show (t:ℤ)-1+1=(t:ℤ) by ring] at h2
    have hb := filled_kernel_budget_full (2*(m:ℤ)) (t:ℤ)
      (f ((t:ℤ)-3)) (f ((t:ℤ)-2)) (f ((t:ℤ)-1)) (f t) (f ((t:ℤ)+1))
      (by omega) (by omega) (by omega) (hf _) (hf _) (hf _) (hf _) (hf _)
      (by dsimp [f]; nlinarith only [h0.1])
      (by dsimp [f]; nlinarith only [h0.2])
      (by dsimp [f]; nlinarith only [h1.1])
      (by dsimp [f]; nlinarith only [h1.2])
      (by dsimp [f]; nlinarith only [h2.1])
      (by dsimp [f]; nlinarith only [h2.2])
      (by dsimp [f]; nlinarith only [h3.1])
      (by dsimp [f]; nlinarith only [h3.2])
    unfold sliceA
    rw [show (t:ℤ)-1-2=(t:ℤ)-3 by ring,
      show (t:ℤ)+1-2=(t:ℤ)-1 by ring]
    dsimp [f] at hb
    nlinarith only [hb]

#print axioms source_slice_budget
end Swarm.BBFM7.PosteriorKernelCurvature
