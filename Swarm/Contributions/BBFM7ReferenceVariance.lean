import BBFM.Binary.Results
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Literal dyadic reference variance

The variance in the actual reference bit law used by #143, #149 and
#160, with its actual floor capacities. The upper bounds telescope
finite dyadic sums rather than requiring an improper integral.
-/

open scoped BigOperators
open Finset

namespace Swarm.BBFM7.ReferenceVariance

noncomputable section

def p (t : ℝ) : ℝ := 1/(1+Real.exp t)
def v (t : ℝ) : ℝ := p t*(1-p t)

lemma p_nonneg (t : ℝ) : 0 ≤ p t := by unfold p; positivity

lemma p_le_half (t : ℝ) (ht : 0 ≤ t) : p t ≤ 1/2 := by
  have he : 1 ≤ Real.exp t := by
    simpa using Real.exp_le_exp.mpr ht
  unfold p
  apply (div_le_iff₀ (by positivity : 0 < 1+Real.exp t)).2
  linarith

lemma v_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ v t := by
  unfold v
  exact mul_nonneg (p_nonneg t) (by linarith only [p_le_half t ht])

lemma v_le_quarter (t : ℝ) : v t ≤ 1/4 := by
  unfold v
  nlinarith only [sq_nonneg (p t-1/2)]

lemma v_formula (t : ℝ) : v t = Real.exp t/(1+Real.exp t)^2 := by
  unfold v p
  have h : 1+Real.exp t ≠ 0 := by positivity
  field_simp [h]
  ring

lemma v_neg_formula (t : ℝ) :
    v t = Real.exp (-t)/(1+Real.exp (-t))^2 := by
  rw [v_formula,Real.exp_neg]
  have hp : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have h₁ : 1+Real.exp t ≠ 0 := by positivity
  have h₂ : 1+(Real.exp t)⁻¹ ≠ 0 := by positivity
  field_simp [hp,h₁,h₂]
  ring

lemma v_le_decay (t : ℝ) : v t ≤ Real.exp (-t) := by
  rw [v_neg_formula]
  apply (div_le_iff₀ (by positivity : 0 < (1+Real.exp (-t))^2)).2
  have h : 1 ≤ (1+Real.exp (-t))^2 := by
    nlinarith only [Real.exp_pos (-t),sq_nonneg (Real.exp (-t))]
  simpa using mul_le_mul_of_nonneg_left h (Real.exp_pos (-t)).le

lemma p_antitone {s t : ℝ} (h : s ≤ t) : p t ≤ p s := by
  unfold p
  exact div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by linarith only [Real.exp_le_exp.mpr h])

lemma v_antitone {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : v t ≤ v s := by
  have hps := p_le_half s hs
  have hpt := p_le_half t (hs.trans h)
  have hp := p_antitone h
  unfold v
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ 1-p s-p t by linarith only [hps,hpt])]

lemma v_lower_of_exp_le (t E : ℝ) (ht : 0 ≤ t)
    (hE : Real.exp t ≤ E) : E/(1+E)^2 ≤ v t := by
  let a := Real.exp t
  have ha : 1 ≤ a := by
    dsimp [a]
    simpa using Real.exp_le_exp.mpr ht
  have hE' : a ≤ E := hE
  have hE0 : 0 ≤ E := by linarith only [ha,hE']
  have hprod : 0 ≤ a*E-1 := by
    have hp := mul_nonneg (sub_nonneg.mpr ha) hE0
    linarith
  rw [v_formula]
  apply (div_le_div_iff₀ (by positivity : 0 < (1+E)^2)
    (by positivity : 0 < (1+Real.exp t)^2)).2
  change E*(1+a)^2 ≤ a*(1+E)^2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hE') hprod]

private lemma exp_nat (t : ℝ) (n : ℕ) :
    Real.exp ((n:ℝ)*t) = (Real.exp t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,ih,pow_succ]

private lemma exp_one_upper : Real.exp 1 ≤ 11/4 := by
  have h := Real.exp_bound' (x := (1:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private lemma exp_one_lower : (8/3:ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private lemma exp_three_quarters : Real.exp (3/4:ℝ) ≤ 11/5 := by
  have h := Real.exp_bound' (x := (3/4:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

lemma exp_neg_one_upper : Real.exp (-1) ≤ 3/8 := by
  rw [Real.exp_neg,← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  linarith only [exp_one_lower]

private lemma exp_neg_eight_upper : Real.exp (-8) ≤ (3/8:ℝ)^8 := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_upper 8
  rw [← exp_nat] at h
  simpa [show ((8 : ℕ) : ℝ) * (-1) = -8 by norm_num] using h

private lemma exp_two_upper : Real.exp 2 ≤ 8 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_upper 2
  rw [← exp_nat] at h
  norm_num at h
  linarith

private lemma exp_three_upper : Real.exp 3 ≤ 21 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_upper 3
  rw [← exp_nat] at h
  norm_num at h
  linarith

private lemma exp_three_halves_upper : Real.exp (3/2:ℝ) ≤ 5 := by
  have h := pow_le_pow_left₀ (Real.exp_pos (3/4)).le exp_three_quarters 2
  rw [← exp_nat] at h
  norm_num at h
  linarith

private lemma variance_at_one (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 1) : 3/16 ≤ v t := by
  have h := v_lower_of_exp_le t 3 ht
    ((Real.exp_le_exp.mpr hh).trans (exp_one_upper.trans (by norm_num)))
  norm_num at h
  exact h

private lemma variance_at_two (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 2) : 8/81 ≤ v t := by
  have h := v_lower_of_exp_le t 8 ht
    ((Real.exp_le_exp.mpr hh).trans exp_two_upper)
  norm_num at h
  exact h

private lemma variance_at_three_quarters (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 3/4) :
    1/5 ≤ v t := by
  have h := v_lower_of_exp_le t (9/4) ht
    ((Real.exp_le_exp.mpr hh).trans (exp_three_quarters.trans (by norm_num)))
  norm_num at h
  linarith

private lemma variance_at_three_halves (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 3/2) :
    5/36 ≤ v t := by
  have h := v_lower_of_exp_le t 5 ht
    ((Real.exp_le_exp.mpr hh).trans exp_three_halves_upper)
  norm_num at h
  exact h

private lemma variance_at_three (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 3) :
    1/24 ≤ v t := by
  have h := v_lower_of_exp_le t 21 ht
    ((Real.exp_le_exp.mpr hh).trans exp_three_upper)
  norm_num at h
  linarith

/-- Derivative of the actual logistic function; used only to prove a
finite secant. No integral evaluation is an input. -/
lemma p_deriv (t : ℝ) : HasDerivAt p (-v t) t := by
  have h : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  have h' : HasDerivAt (fun x : ℝ => (1 + Real.exp x)⁻¹)
      (-(Real.exp t) / (1 + Real.exp t) ^ 2) t :=
    h.inv (by positivity : 1 + Real.exp t ≠ 0)
  have heq : p = fun x : ℝ => (1 + Real.exp x)⁻¹ := by
    funext x
    simp [p]
  rw [heq, v_formula]
  exact h'.congr_deriv (by ring)

theorem logistic_secant {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (t-s)*v t ≤ p s-p t := by
  rcases eq_or_lt_of_le hst with he | hh
  · subst t
    simp
  have hc : Continuous p := by
    unfold p
    exact continuous_const.div (continuous_const.add Real.continuous_exp)
      (fun x => by
        have hpos : 0 < (1:ℝ)+Real.exp x := add_pos zero_lt_one (Real.exp_pos x)
        exact ne_of_gt hpos)
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope p (fun x => -v x)
    hh hc.continuousOn (fun x _ => p_deriv x)
  have hvc := v_antitone (hs.trans hc'.1.le) hc'.2.le
  have he' := (eq_div_iff (sub_ne_zero.mpr hh.ne')).mp he
  have hp := mul_le_mul_of_nonneg_left hvc (sub_nonneg.mpr hst)
  nlinarith only [he',hp]

def stride (i : ℕ) : ℕ := 2^i

def D (i : ℕ) : ℝ := (stride i : ℝ)

lemma D_pos (i : ℕ) : 0 < D i := by unfold D stride; positivity

lemma D_eq (i : ℕ) : D i = (2:ℝ)^i := by simp [D,stride]

lemma D_succ (i : ℕ) : D (i+1) = 2*D i := by
  rw [D_eq,D_eq,pow_succ]
  ring

def term (m : ℕ) (l : ℝ) (i : ℕ) : ℝ :=
  2*((m/stride i:ℕ):ℝ)*(D i)^2*v (l*D i)

def Vsum (m : ℕ) (l : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ range d, term m l i

/-- The literal reference variance, with all actual dyadic capacities. -/
def V (m : ℕ) (l : ℝ) : ℝ := Vsum m l (Nat.log 2 m+1)

def tailV (m : ℕ) (l cutoff : ℝ) : ℝ :=
  ∑ i ∈ range (Nat.log 2 m+1), if cutoff < D i then term m l i else 0

lemma term_nonneg (m : ℕ) (l : ℝ) (hl : 0 ≤ l) (i : ℕ) : 0 ≤ term m l i := by
  unfold term
  exact mul_nonneg (by positivity)
    (v_nonneg _ (mul_nonneg hl (D_pos i).le))

private lemma capacity (m i : ℕ) :
    (m:ℝ)-D i ≤ ((m/stride i:ℕ):ℝ)*D i ∧
    ((m/stride i:ℕ):ℝ)*D i ≤ (m:ℝ) := by
  have hw : 0 < stride i := by unfold stride; positivity
  have he : (m/stride i)*stride i+m%stride i=m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m (stride i)
  have hmod := Nat.mod_lt m hw
  have he' : ((m/stride i:ℕ):ℝ)*D i+((m%stride i:ℕ):ℝ)=(m:ℝ) := by
    unfold D
    exact_mod_cast he
  have hmod' : ((m%stride i:ℕ):ℝ)<D i := by
    unfold D
    exact_mod_cast hmod
  have h0 : 0 ≤ ((m%stride i:ℕ):ℝ) := by positivity
  exact ⟨by linarith,by linarith⟩

lemma term_upper (m : ℕ) (l : ℝ) (hl : 0 ≤ l) (i : ℕ) :
    term m l i ≤ 2*(m:ℝ)*D i*v (l*D i) := by
  have hh := mul_le_mul_of_nonneg_right (capacity m i).2
    (mul_nonneg (D_pos i).le (v_nonneg _ (mul_nonneg hl (D_pos i).le)))
  unfold term
  nlinarith only [hh]

/-- Generic finite dyadic sum. -/
def dyadSum (f : ℝ → ℝ) (t : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ range d, f (t*D i)

lemma dyadSum_succ (f : ℝ → ℝ) (t : ℝ) (d : ℕ) :
    dyadSum f t (d+1) = f t + dyadSum f (2*t) d := by
  unfold dyadSum
  rw [Finset.sum_range_succ']
  have he : (∑ i ∈ range d, f (t*D (i+1))) =
      ∑ i ∈ range d, f ((2*t)*D i) := by
    apply sum_congr rfl
    intro i _
    rw [D_succ]
    congr 1
    ring
  rw [he]
  simp [D,stride,add_comm]

/-- Finite telescoping upper bound. Compare the endpoint variance
to the logistic mass of its preceding half-interval. -/
theorem dyadic_variance_sum (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    dyadSum (fun x => x*v x) t d ≤ 2*p (t/2) := by
  induction d generalizing t with
  | zero =>
    simp only [dyadSum,range_zero,sum_empty]
    exact mul_nonneg (by norm_num) (p_nonneg _)
  | succ d ih =>
    rw [dyadSum_succ]
    have h := logistic_secant (s := t/2) (t := t) (by linarith) (by linarith)
    have h' := ih (2*t) (by linarith)
    rw [show 2*t/2=t by ring] at h'
    linarith only [h,h']

theorem variance_small_upper (m : ℕ) (l : ℝ) (hl : 0 < l) :
    V m l ≤ 2*(m:ℝ)/l := by
  have hs := dyadic_variance_sum l hl.le (Nat.log 2 m+1)
  have hhalf := p_le_half (l/2) (by positivity)
  have hsum : l*V m l ≤ (2*(m:ℝ))*dyadSum (fun x => x*v x) l (Nat.log 2 m+1) := by
    unfold V Vsum dyadSum
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (term_upper m l hl.le i) hl.le
    convert h using 1
    ring
  have hmul := mul_le_mul_of_nonneg_left
    (show dyadSum (fun x => x*v x) l (Nat.log 2 m+1) ≤ 1 by linarith only [hs,hhalf])
    (show 0 ≤ 2*(m:ℝ) by positivity)
  apply (le_div_iff₀ hl).2
  nlinarith only [hsum,hmul]

private lemma D_sum (d : ℕ) : (∑ i ∈ range d, D i) = D d-1 := by
  induction d with
  | zero => simp [D,stride]
  | succ d ih =>
    rw [sum_range_succ,ih,D_succ]
    ring

theorem variance_global_upper (m : ℕ) (hm : 0 < m) (l : ℝ) (hl : 0 ≤ l) :
    V m l ≤ (m:ℝ)^2 := by
  have hpow := Nat.pow_log_le_self 2 (ne_of_gt hm)
  have hpow' : D (Nat.log 2 m) ≤ (m:ℝ) := by
    unfold D stride
    exact_mod_cast hpow
  have hsum : V m l ≤ (m:ℝ)/2*(∑ i ∈ range (Nat.log 2 m+1), D i) := by
    unfold V Vsum
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (v_le_quarter (l*D i))
      (show 0 ≤ 2 * (m : ℝ) * D i from mul_nonneg (by positivity) (D_pos i).le)
    exact (term_upper m l hl i).trans (by linarith only [h])
  rw [D_sum,D_succ] at hsum
  have hh := mul_le_mul_of_nonneg_left hpow' (show 0 ≤ (m:ℝ) by positivity)
  nlinarith only [hsum,hh,show 0 ≤ (m:ℝ) by positivity]

private lemma pow_index (n : ℕ) : n+1 ≤ stride n := by
  induction n with
  | zero => norm_num [stride]
  | succ n ih =>
    unfold stride at *
    rw [pow_succ]
    omega

private lemma scale_exists (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) :
    ∃ i : ℕ, 1/2 < l*D i ∧ l*D i ≤ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/l)
  have hpow : (n:ℝ)+1 ≤ D n := by
    unfold D
    exact_mod_cast pow_index n
  have hn' := (div_lt_iff₀ hl).mp hn
  have hlarge : 1 < l*D n := by
    have hh := mul_le_mul_of_nonneg_left hpow hl.le
    nlinarith only [hh,hn',hl]
  have go : ∀ n : ℕ, 1 < l*D n → ∃ i : ℕ, 1/2 < l*D i ∧ l*D i ≤ 1 := by
    intro n
    induction n with
    | zero => intro h; simp [D, stride] at h; linarith
    | succ n ih =>
      intro h
      by_cases hn : l*D n ≤ 1
      · rw [D_succ] at h
        exact ⟨n,by nlinarith only [h],hn⟩
      · exact ih (lt_of_not_ge hn)
  exact go n hlarge

private lemma reserve_term (m : ℕ) (l : ℝ) (hl : 0 ≤ l) (i : ℕ)
    (hcap : 16*D i ≤ (m:ℝ)) (c : ℝ) (hc : 0 ≤ c) (hv : c ≤ v (l*D i)) :
    (15/8:ℝ)*(m:ℝ)*(l*D i)*c ≤ l*term m l i := by
  have hf := (capacity m i).1
  have hf' : (15/16:ℝ)*(m:ℝ) ≤ ((m/stride i:ℕ):ℝ)*D i := by
    linarith only [hf,hcap]
  have h := mul_le_mul hf' hv hc
    (mul_nonneg (by positivity) (D_pos i).le)
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (D_pos i).le)
  unfold term
  nlinarith only [hh]

private lemma selected_mem (m i : ℕ) (h : D i ≤ (m:ℝ)) :
    i ∈ range (Nat.log 2 m+1) := by
  have hh : (2:ℕ)^i ≤ m := by
    unfold D stride at h
    exact_mod_cast h
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hh))

private lemma two_terms_le (m : ℕ) (l : ℝ) (hl : 0 ≤ l) (i : ℕ)
    (h1 : i ∈ range (Nat.log 2 m+1))
    (h2 : i+1 ∈ range (Nat.log 2 m+1)) :
    term m l i+term m l (i+1) ≤ V m l := by
  have hsub : ({i,i+1}:Finset ℕ) ⊆ range (Nat.log 2 m+1) := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h1
    · exact h2
  have h := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => term_nonneg m l hl j)
  unfold V Vsum
  simpa [show i ≠ i+1 by omega] using h

private lemma three_terms_le (m : ℕ) (l : ℝ) (hl : 0 ≤ l) (i : ℕ)
    (h1 : i ∈ range (Nat.log 2 m+1))
    (h2 : i+1 ∈ range (Nat.log 2 m+1))
    (h3 : i+2 ∈ range (Nat.log 2 m+1)) :
    term m l i+term m l (i+1)+term m l (i+2) ≤ V m l := by
  have hsub : ({i,i+1,i+2}:Finset ℕ) ⊆ range (Nat.log 2 m+1) := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have h := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => term_nonneg m l hl j)
  unfold V Vsum
  simpa [show i ≠ i+1 by omega,show i ≠ i+2 by omega,
    show i+1 ≠ i+2 by omega,add_assoc] using h

/-- The unchanged #143 lower variance constant on the small-tilt regime.
The selected scales have actual floor capacities, not idealized counts. -/
theorem variance_small_lower (m : ℕ) (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1)
    (hn : 65536 ≤ (m:ℝ)*l) : (m:ℝ)/(2*l) ≤ V m l := by
  obtain ⟨i,hlo,hhi⟩ := scale_exists l hl hl1
  let u := l*D i
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu0 : 1/2 ≤ u := hlo.le
  have hu1 : u ≤ 1 := hhi
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hcap : 64*D i ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith only [hhi,hn]
  have hD1 : D (i+1)=2*D i := D_succ i
  have hD2 : D (i+2)=4*D i := by
    rw [show i+2=i+1+1 by omega,D_succ,hD1]
    ring
  have hcap0 : 16*D i ≤ (m:ℝ) := by
    linarith only [hcap,(D_pos i).le]
  have hcap1 : 16*D (i+1) ≤ (m:ℝ) := by
    rw [hD1]
    linarith only [hcap,(D_pos i).le]
  have hcap2 : 16*D (i+2) ≤ (m:ℝ) := by
    rw [hD2]
    linarith only [hcap]
  have hmem0 := selected_mem m i (by linarith only [hcap0,(D_pos i).le])
  have hmem1 := selected_mem m (i+1) (by linarith only [hcap1,(D_pos (i+1)).le])
  have hmem2 := selected_mem m (i+2) (by linarith only [hcap2,(D_pos (i+2)).le])
  have hu2 : l*D (i+1)=2*u := by rw [hD1]; dsimp [u]; ring
  have hu4 : l*D (i+2)=4*u := by rw [hD2]; dsimp [u]; ring
  have hLV : (m:ℝ)/2 ≤ l*V m l := by
    by_cases h : 3/4 ≤ u
    · have h0 := reserve_term m l hl.le i hcap0 (3/16) (by norm_num)
        (variance_at_one u hu hu1)
      have h1 := reserve_term m l hl.le (i+1) hcap1 (8/81) (by norm_num)
        (by rw [hu2]; exact variance_at_two (2*u) (by linarith) (by linarith))
      rw [hu2] at h1
      change (15/8:ℝ)*(m:ℝ)*u*(3/16) ≤ l*term m l i at h0
      have hsum := mul_le_mul_of_nonneg_left (two_terms_le m l hl.le i hmem0 hmem1) hl.le
      have hp := mul_le_mul_of_nonneg_left h hm
      nlinarith only [h0,h1,hsum,hp,hm]
    · have h' : u ≤ 3/4 := le_of_lt (lt_of_not_ge h)
      have h0 := reserve_term m l hl.le i hcap0 (1/5) (by norm_num)
        (variance_at_three_quarters u hu h')
      have h1 := reserve_term m l hl.le (i+1) hcap1 (5/36) (by norm_num)
        (by rw [hu2]; exact variance_at_three_halves (2*u) (by linarith) (by linarith))
      have h2 := reserve_term m l hl.le (i+2) hcap2 (1/24) (by norm_num)
        (by rw [hu4]; exact variance_at_three (4*u) (by linarith) (by linarith))
      rw [hu2] at h1
      rw [hu4] at h2
      change (15/8:ℝ)*(m:ℝ)*u*(1/5) ≤ l*term m l i at h0
      have hsum := mul_le_mul_of_nonneg_left
        (three_terms_le m l hl.le i hmem0 hmem1 hmem2) hl.le
      have hp := mul_le_mul_of_nonneg_left hu0 hm
      nlinarith only [h0,h1,h2,hsum,hp,hm]
  apply (div_le_iff₀ (show 0 < 2*l by positivity)).2
  nlinarith only [hLV]

/-- A finite geometric majorant for a dyadic sequence, with no series limit. -/
theorem dyad_geometric (f : ℝ → ℝ) (a r : ℝ) (ha : 0 ≤ a)
    (_hr : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ t ≥ a, 0 ≤ f t)
    (hstep : ∀ t ≥ a, f (2*t) ≤ r*f t)
    (t : ℝ) (ht : a ≤ t) (d : ℕ) :
    dyadSum f t d ≤ f t/(1-r) := by
  induction d generalizing t with
  | zero =>
    simp only [dyadSum,range_zero,sum_empty]
    exact div_nonneg (hf t ht) (sub_nonneg.mpr hr1.le)
  | succ d ih =>
    rw [dyadSum_succ]
    have ht2 : a ≤ 2*t := by linarith
    have h := ih (2*t) ht2
    have hh := div_le_div_of_nonneg_right (hstep t ht) (sub_nonneg.mpr hr1.le)
    calc
      _ ≤ f t+(r*f t)/(1-r) := add_le_add le_rfl (h.trans hh)
      _ = _ := by field_simp [ne_of_gt (sub_pos.mpr hr1)]; ring

private lemma decay_after (l a t : ℝ) (hl : 0 < l) (ha : 1 ≤ l*a)
    (hat : a ≤ t) : t*Real.exp (-l*t) ≤ a*Real.exp (-l*a) := by
  have ha0 : 0 < a := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hl.le h
    linarith
  have hp := mul_nonneg (show 0 ≤ l*a-1 by linarith) (sub_nonneg.mpr hat)
  have hex := Real.add_one_le_exp (l*(t-a))
  have h := mul_le_mul_of_nonneg_left hex ha0.le
  have h' : t ≤ a*Real.exp (l*(t-a)) := by nlinarith only [hp,h]
  have h'' := mul_le_mul_of_nonneg_right h' (Real.exp_pos (-l*t)).le
  have he : Real.exp (l*(t-a))*Real.exp (-l*t)=Real.exp (-l*a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (a*Real.exp (l*(t-a)))*Real.exp (-l*t) := h''
    _ = _ := by rw [mul_assoc,he]

private lemma decay_double (l t : ℝ) :
    (2*t)*Real.exp (-l*(2*t)) =
      (2*Real.exp (-l*t))*(t*Real.exp (-l*t)) := by
  rw [show -l*(2*t)=(-l*t)+(-l*t) by ring,Real.exp_add]
  ring

private lemma cut_sum_bound (f : ℝ → ℝ) (a r B : ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B)
    (hf : ∀ t ≥ a, 0 ≤ f t)
    (hstep : ∀ t ≥ a, f (2*t) ≤ r*f t)
    (hcap : ∀ t ≥ a, f t/(1-r) ≤ B)
    (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    dyadSum (fun x => if a ≤ x then f x else 0) t d ≤ B := by
  induction d generalizing t with
  | zero => simpa [dyadSum] using hB
  | succ d ih =>
    by_cases ht' : a ≤ t
    · have he : dyadSum (fun x => if a ≤ x then f x else 0) t (d+1) =
          dyadSum f t (d+1) := by
        unfold dyadSum
        apply sum_congr rfl
        intro i _
        have hi : 1 ≤ D i := by
          rw [D_eq]
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hit : a ≤ t*D i := by
          have h := mul_le_mul_of_nonneg_left hi ht
          rw [mul_one] at h
          exact ht'.trans h
        dsimp only
        simp only [hit, ↓reduceIte]
      rw [he]
      exact (dyad_geometric f a r ha hr hr1 hf hstep t ht' (d+1)).trans (hcap t ht')
    · rw [dyadSum_succ]
      simp only [ht', ↓reduceIte, zero_add]
      exact ih (2*t) (by positivity)

/-- Uniform high-stride envelope at effective angles >=8.
Using ratio 1/4 rather than a numerical approximation to the
exponential makes the final 1/50 reserve rational. -/
theorem high_angle_sum (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    dyadSum (fun x => if 8 ≤ x then x*Real.exp (-x) else 0) t d
      ≤ (32/3:ℝ)*(3/8)^8 := by
  apply cut_sum_bound (fun x => x*Real.exp (-x)) 8 (1/4) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro x hx
    positivity
  · intro x hx
    have he := (Real.exp_le_exp.mpr (show -x ≤ -8 by linarith)).trans exp_neg_eight_upper
    have hh : 2*Real.exp (-x) ≤ 1/4 := by
      norm_num at he
      linarith
    rw [show 2*x*Real.exp (-(2*x))=(2*Real.exp (-x))*(x*Real.exp (-x)) by
      simpa using decay_double 1 x]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · intro x hx
    have h := decay_after 1 8 x (by norm_num) (by norm_num) hx
    norm_num at h
    have h' := mul_le_mul_of_nonneg_left exp_neg_eight_upper (by norm_num : 0 ≤ (8:ℝ))
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1-1/4)).2
    nlinarith only [h,h']
  · exact ht

theorem variance_small_tail (m : ℕ) (l : ℝ) (hl : 0 < l) :
    l*tailV m l (8/l) ≤ (2*(m:ℝ))*((32/3:ℝ)*(3/8)^8) := by
  have hsum : l*tailV m l (8/l) ≤
      (2*(m:ℝ))*dyadSum (fun x => if 8 ≤ x then x*Real.exp (-x) else 0)
        l (Nat.log 2 m+1) := by
    unfold tailV dyadSum
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h : 8/l < D i
    · have h' : 8 ≤ l*D i := by
        have := (div_lt_iff₀ hl).mp h
        nlinarith only [this]
      dsimp only
      simp only [h, h', ↓reduceIte]
      have hu := mul_le_mul_of_nonneg_left (term_upper m l hl.le i) hl.le
      have he := mul_le_mul_of_nonneg_left (v_le_decay (l*D i))
        (show 0 ≤ 2 * (m : ℝ) * (l * D i) from mul_nonneg (by positivity) (mul_nonneg hl.le (D_pos i).le))
      nlinarith only [hu,he]
    · dsimp only
      simp only [h, ↓reduceIte, mul_zero]
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hl.le (D_pos i).le) (by positivity))
      · simp
  exact hsum.trans (mul_le_mul_of_nonneg_left (high_angle_sum l hl.le _)
    (by positivity))

/-- The actual retained reference variance in #143 is at least 49/50
in the entire small-tilt regime. -/
theorem small_reserve (m : ℕ) (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1)
    (hn : 65536 ≤ (m:ℝ)*l) :
    tailV m l (8/l) ≤ V m l/50 := by
  have h := variance_small_tail m l hl
  have hv := variance_small_lower m l hl hl1 hn
  have hv' := (div_le_iff₀ (show 0 < 2*l by positivity)).mp hv
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hnum : 2*((32/3:ℝ)*(3/8)^8) ≤ 1/100 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hnum hm
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [h,hv',hmul]

private lemma large_decay_ratio (l t : ℝ) (hl : 1 ≤ l) (ht : 2 ≤ t) :
    (2*t)*Real.exp (-l*(2*t)) ≤ (1/2)*(t*Real.exp (-l*t)) := by
  have hlt : 2 ≤ l*t := by
    nlinarith only [hl, ht]
  have he : Real.exp (-l*t) ≤ (3/8:ℝ)^2 := by
    have h := Real.exp_le_exp.mpr (show -l*t ≤ -2 by linarith only [hlt])
    have h' := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_upper 2
    rw [← exp_nat] at h'
    have h'' : Real.exp (-2) ≤ (3/8:ℝ)^2 := by
      simpa [show ((2 : ℕ) : ℝ) * (-1) = -2 by norm_num] using h'
    exact h.trans h''
  rw [decay_double]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [he]) (by positivity)

private lemma large_decay_sum (l : ℝ) (hl : 1 ≤ l) (d : ℕ) :
    dyadSum (fun t => t*Real.exp (-l*t)) 1 d ≤ (5/2)*Real.exp (-l) := by
  cases d with
  | zero => simp [dyadSum]; positivity
  | succ d =>
    rw [dyadSum_succ]
    simp only [one_mul, mul_one]
    have hs := dyad_geometric (fun t => t*Real.exp (-l*t)) 2 (1/2)
      (by norm_num) (by norm_num) (by norm_num)
      (fun t ht => by positivity) (fun t ht => large_decay_ratio l t hl ht) 2 le_rfl d
    have h := Real.exp_le_exp.mpr (show -l ≤ -1 by linarith)
    have he := h.trans exp_neg_one_upper
    have hE : Real.exp (-(l*2))=(Real.exp (-l))^2 := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    have hs' : dyadSum (fun t => t*Real.exp (-l*t)) 2 d ≤ 4*Real.exp (-(l*2)) := by
      convert hs using 1
      norm_num
      ring
    have hp := mul_le_mul_of_nonneg_right he (Real.exp_pos (-l)).le
    rw [hE, pow_two] at hs'
    linarith only [hs', hp]

theorem variance_large_upper (m : ℕ) (l : ℝ) (hl : 1 ≤ l) :
    V m l ≤ 5*(m:ℝ)*Real.exp (-l) := by
  have hsum : V m l ≤ 2*(m:ℝ)*dyadSum (fun t => t*Real.exp (-l*t)) 1
      (Nat.log 2 m+1) := by
    unfold V Vsum dyadSum
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    dsimp only
    simp only [one_mul]
    have hu := term_upper m l (by linarith) i
    have hv := mul_le_mul_of_nonneg_left (v_le_decay (l * D i))
      (show 0 ≤ 2 * (m : ℝ) * D i from mul_nonneg (by positivity) (D_pos i).le)
    have hmul := hu.trans hv
    rw [show -(l * D i) = -l * D i by ring] at hmul
    nlinarith only [hmul]
  have hh := mul_le_mul_of_nonneg_left (large_decay_sum l hl (Nat.log 2 m + 1)) (show 0 ≤ 2*(m:ℝ) by positivity)
  nlinarith only [hsum,hh]

theorem variance_large_lower (m : ℕ) (l : ℝ) (hl : 1 ≤ l) :
    (m:ℝ)*Real.exp (-l) ≤ V m l := by
  let z := Real.exp (-l)
  have hz := Real.exp_pos (-l)
  have hz1 : z ≤ 3/8 :=
    (Real.exp_le_exp.mpr (show -l ≤ -1 by linarith)).trans exp_neg_one_upper
  have hden : (1+z)^2 ≤ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hz1) (show 0 ≤ 3/8+z by positivity)
    nlinarith only [hp,hz1]
  have hv : z/2 ≤ v l := by
    rw [v_neg_formula]
    change z/2 ≤ z/(1+z)^2
    apply (le_div_iff₀ (by positivity : 0 < (1+z)^2)).2
    nlinarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ z/2 by positivity)]
  have ht : term m l 0=2*(m:ℝ)*v l := by simp [term,D,stride]
  have hs : term m l 0 ≤ V m l := by
    unfold V Vsum
    exact single_le_sum (fun i _ => term_nonneg m l (by linarith) i)
      (mem_range.mpr (by omega))
  rw [ht] at hs
  nlinarith only [hs,mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*(m:ℝ) by positivity)]

private lemma large_cut_sum (l : ℝ) (hl : 1 ≤ l) (d : ℕ) :
    dyadSum (fun t => if 16 ≤ t then t*Real.exp (-l*t) else 0) 1 d
      ≤ 32*Real.exp (-(l*16)) := by
  apply cut_sum_bound (fun t => t*Real.exp (-l*t)) 16 (1/2) _
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  · intro t ht
    positivity
  · intro t ht
    exact large_decay_ratio l t hl (by linarith)
  · intro t ht
    have h := decay_after l 16 t (by linarith) (by linarith) ht
    rw [show -(l * 16) = -l * 16 by ring, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
    linarith only [h]
  · norm_num

theorem variance_large_tail (m : ℕ) (l : ℝ) (hl : 1 ≤ l) :
    tailV m l 8 ≤ (m:ℝ)*Real.exp (-l)/50 := by
  have hsum : tailV m l 8 ≤ 2*(m:ℝ)*dyadSum
      (fun t => if 16 ≤ t then t*Real.exp (-l*t) else 0) 1 (Nat.log 2 m+1) := by
    unfold tailV dyadSum
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simp only [one_mul]
    by_cases h : (8:ℝ) < D i
    · have hi : 4 ≤ i := by
        by_contra! hh
        interval_cases i
        all_goals norm_num [D,stride] at h
      have hi' : (16:ℝ) ≤ D i := by
        have hp : (2:ℕ)^4 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
        unfold D stride
        exact_mod_cast hp
      simp only [h, hi', ↓reduceIte]
      have hu := term_upper m l (by linarith) i
      have hv := mul_le_mul_of_nonneg_left (v_le_decay (l * D i))
        (show 0 ≤ 2 * (m : ℝ) * D i from mul_nonneg (by positivity) (D_pos i).le)
      have hmul := hu.trans hv
      rw [show -(l * D i) = -l * D i by ring] at hmul
      nlinarith only [hmul]
    · simp only [h, ↓reduceIte]
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (D_pos i).le (by positivity))
      · simp
  have hcut := mul_le_mul_of_nonneg_left (large_cut_sum l hl (Nat.log 2 m + 1)) (show 0 ≤ 2*(m:ℝ) by positivity)
  have hE : Real.exp (-(l*16))=Real.exp (-l)*Real.exp (-(15*l)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : Real.exp (-(15*l)) ≤ (3/8:ℝ)^15 := by
    have h := Real.exp_le_exp.mpr (show -(15*l) ≤ -15 by linarith)
    have h' := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_upper 15
    rw [← exp_nat] at h'
    have h'' : Real.exp (-15) ≤ (3/8:ℝ)^15 := by
      simpa [show ((15 : ℕ) : ℝ) * (-1) = -15 by norm_num] using h'
    exact h.trans h''
  have hnum : 64*(3/8:ℝ)^15 ≤ 1/50 := by norm_num
  have hp := mul_le_mul_of_nonneg_left (show 64*Real.exp (-(15*l)) ≤ 1/50 by linarith only [he,hnum])
    (show 0 ≤ (m:ℝ)*Real.exp (-l) by positivity)
  rw [hE] at hcut
  nlinarith only [hsum,hcut,hp]

theorem large_reserve (m : ℕ) (l : ℝ) (hl : 1 ≤ l) :
    tailV m l 8 ≤ V m l/50 := by
  have h := variance_large_tail m l hl
  have hv := variance_large_lower m l hl
  linarith only [h,hv]

end

#print axioms variance_global_upper
#print axioms variance_small_upper
#print axioms variance_small_lower
#print axioms small_reserve
#print axioms variance_large_upper
#print axioms variance_large_lower
#print axioms large_reserve

end Swarm.BBFM7.ReferenceVariance
