import Swarm.Contributions.BBFM7QuadraticEdgeMoments

open Finset Polynomial BinaryResearch

namespace Swarm.BBFM7.QuadraticEdge

/-- The population-deficit moment after the index shift in the product
second difference. -/
def shiftedDeficit (m s : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (m+1), fallNorm (2*m) (2*j) s * w j *
    ((((2*m-2*j+s : ℕ) : ℚ)/((2*m : ℕ) : ℚ))^2)

lemma shiftedDeficit_nonneg (m s : ℕ) (w : ℕ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ shiftedDeficit m s w :=
  sum_nonneg fun j _ => mul_nonneg (mul_nonneg (fallNorm_nonneg _ _ _) (hw j)) (sq_nonneg _)

lemma shiftedDeficit_split (m s : ℕ) (w : ℕ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    shiftedDeficit m s w ≤ 2*weightedDeficit m s w +
      2*((s : ℚ)/((2*m : ℕ) : ℚ))^2*weightedMoment m s w := by
  unfold shiftedDeficit weightedDeficit weightedMoment
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  let d : ℚ := ((2*m-2*j : ℕ) : ℚ)/((2*m : ℕ) : ℚ)
  let e : ℚ := (s : ℚ)/((2*m : ℕ) : ℚ)
  have he : (((2*m-2*j+s : ℕ) : ℚ)/((2*m : ℕ) : ℚ)) = d+e := by
    dsimp [d,e]
    rw [Nat.cast_add, add_div]
  have hq : (d+e)^2 ≤ 2*d^2+2*e^2 := by nlinarith only [sq_nonneg (d-e)]
  have h := mul_le_mul_of_nonneg_left hq
    (mul_nonneg (fallNorm_nonneg (2*m) (2*j) s) (hw j))
  rw [he]
  change fallNorm (2*m) (2*j) s * w j * (d+e)^2 ≤
    2*(fallNorm (2*m) (2*j) s*w j*d^2)+2*e^2*(fallNorm (2*m) (2*j) s*w j)
  nlinarith only [h]

/-- Uniform shifted-deficiency budget. This is the substantive bound
used for each positive shift in the factorial curvature decomposition. -/
theorem shiftedDeficit_budget (m s k : ℕ) (w : ℕ → ℚ)
    (hm : 0 < m) (hs : s+1 ≤ k) (hsize : k*k ≤ 2*m)
    (hw0 : ∀ j, 0 ≤ w j) (hw : Monotone w) :
    ((s : ℚ)+1)^2*shiftedDeficit m s w ≤ 14*weightedMoment m s w := by
  let n : ℚ := ((2*m : ℕ) : ℚ)
  let r : ℚ := s
  let t : ℚ := r+1
  let z : ℚ := weightedMoment m s w
  let D : ℚ := weightedDeficit m s w
  let E : ℚ := shiftedDeficit m s w
  let A : ℚ := n*(r+2)*(r+3)
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hk : 1 ≤ k := by omega
  have hkn : k ≤ 2*m := by
    have h : k*1 ≤ k*k := Nat.mul_le_mul_left k hk
    omega
  have hsn : s ≤ 2*m := by omega
  have htn : t ≤ n := by
    dsimp [t,r,n]
    exact_mod_cast (show s+1 ≤ 2*m by omega)
  have hz : 0 ≤ z := weightedMoment_nonneg m s w hw0
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : A*D ≤ (4*n+2*(r+3))*z :=
    weightedDeficit_budget m s w hm hsn hw0 hw
  have ht2 : t^2 ≤ (r+2)*(r+3) := by dsimp [t]; nlinarith only [hr]
  have htn2 : t^2 ≤ n*(r+2) := by
    have h₁ := mul_le_mul_of_nonneg_right htn ht
    have h₂ := mul_le_mul_of_nonneg_left (show t ≤ r+2 by dsimp [t]; linarith) hn.le
    nlinarith only [h₁,h₂]
  have hcmp₁ := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 4*n by positivity)
  have hcmp₂ := mul_le_mul_of_nonneg_right htn2 (show 0 ≤ 2*(r+3) by positivity)
  have hcmp : t^2*(4*n+2*(r+3)) ≤ 6*A := by
    dsimp [A]
    nlinarith only [hcmp₁,hcmp₂]
  have hD' := mul_le_mul_of_nonneg_left hD (sq_nonneg t)
  have hcmp' := mul_le_mul_of_nonneg_right hcmp hz
  have hscaled : A*(t^2*D) ≤ A*(6*z) := by nlinarith only [hD',hcmp']
  have hD6 := le_of_mul_le_mul_left hscaled hA
  have hts : (s+1)*s ≤ 2*m :=
    (Nat.mul_le_mul hs (by omega : s ≤ k)).trans hsize
  have htrn : t*r ≤ n := by
    dsimp [t,r,n]
    exact_mod_cast hts
  have hratio : t*r/n ≤ 1 := by
    apply (div_le_iff₀ hn).2
    simpa using htrn
  have hratio0 : 0 ≤ t*r/n := by positivity
  have hsq : (t*r/n)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hratio0 hratio 2
  have hid : t^2*(r/n)^2 = (t*r/n)^2 := by ring
  rw [← hid] at hsq
  have hsq' := mul_le_mul_of_nonneg_right hsq hz
  have hE : E ≤ 2*D+2*(r/n)^2*z := shiftedDeficit_split m s w hw0
  have hE' := mul_le_mul_of_nonneg_left hE (sq_nonneg t)
  change t^2*E ≤ 14*z
  nlinarith only [hD6,hsq',hE']

/-- Finite geometric sums are bounded by any nonnegative supersolution
of R = 1 + qR. -/
lemma geometric_sum_supersolution (q R : ℚ) (L : ℕ)
    (hq : 0 ≤ q) (hR : 1 ≤ R) (hstep : 1+q*R ≤ R) :
    (∑ l ∈ range L, q^l) ≤ R := by
  induction L with
  | zero => simp; linarith
  | succ L ih =>
      rw [sum_range_succ']
      simp only [pow_zero, pow_succ', ← mul_sum]
      have h := mul_le_mul_of_nonneg_left ih hq
      linarith only [h,hstep]

/-- Assemble normalized first and second differences from all shifts.
Here a,b,c are the left, middle and right contributions of each shift,
and M is the leading falling-factorial moment. The constants deliberately
give a slightly looser large-k threshold than the paper calculation. -/
theorem finite_shift_assembly (k x M : ℚ) (L : ℕ) (a b c : ℕ → ℚ)
    (hk : 1024 ≤ k) (hx : 0 ≤ x) (hsmall : x ≤ 1/65536)
    (hM : 0 ≤ M) (hlead : M ≤ ∑ l ∈ range (L+1), b l)
    (hcurv : ∀ l ∈ range (L+1), k^2*(a l+c l-2*b l) ≤ 128*M*(27*x)^l)
    (hinc0 : k*(c 0-b 0) ≤ 0)
    (hinc : ∀ l ∈ range L, k*(c (l+1)-b (l+1)) ≤ 8*M*(9*x)^(l+1)) :
    7*k*((∑ l ∈ range (L+1), a l)+(∑ l ∈ range (L+1), c l)-
        2*(∑ l ∈ range (L+1), b l)) ≤ ∑ l ∈ range (L+1), b l ∧
    100*k*((∑ l ∈ range (L+1), c l)-(∑ l ∈ range (L+1), b l)) ≤
      ∑ l ∈ range (L+1), b l := by
  let A := ∑ l ∈ range (L+1), a l
  let B := ∑ l ∈ range (L+1), b l
  let C := ∑ l ∈ range (L+1), c l
  have hk0 : 0 < k := by linarith
  have hB : M ≤ B := hlead
  have hgeom := geometric_sum_supersolution (27*x) (129/128) (L+1)
    (by positivity) (by norm_num) (by linarith only [hsmall])
  have hC : k^2*(A+C-2*B) ≤ 129*M := by
    calc
      _ = ∑ l ∈ range (L+1), k^2*(a l+c l-2*b l) := by
        dsimp [A,B,C]
        simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← mul_sum]
      _ ≤ ∑ l ∈ range (L+1), 128*M*(27*x)^l := sum_le_sum hcurv
      _ = 128*M*(∑ l ∈ range (L+1), (27*x)^l) := by rw [mul_sum]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 128*M by positivity)]
  have hB' := mul_le_mul_of_nonneg_left hB hk0.le
  have hbudget := mul_nonneg (show 0 ≤ k-903 by linarith) hM
  have hscaled : k*(7*k*(A+C-2*B)) ≤ k*B := by
    nlinarith only [hC,hB',hbudget]
  have hcurv' := le_of_mul_le_mul_left hscaled hk0
  have hgeom' := geometric_sum_supersolution (9*x) 2 L
    (by positivity) (by norm_num) (by linarith only [hsmall])
  have htail : (∑ l ∈ range L, (9*x)^(l+1)) ≤ 1/800 := by
    simp only [pow_succ', ← mul_sum]
    have h := mul_le_mul_of_nonneg_left hgeom' (show 0 ≤ 9*x by positivity)
    linarith only [h,hsmall]
  have hinc' : k*(C-B) ≤ M/100 := by
    calc
      _ = ∑ l ∈ range (L+1), k*(c l-b l) := by
        dsimp [B,C]
        simp only [mul_sub,sum_sub_distrib,← mul_sum]
      _ ≤ ∑ l ∈ range L, k*(c (l+1)-b (l+1)) := by
        rw [sum_range_succ']
        linarith only [hinc0]
      _ ≤ ∑ l ∈ range L, 8*M*(9*x)^(l+1) := sum_le_sum hinc
      _ = 8*M*(∑ l ∈ range L, (9*x)^(l+1)) := by rw [mul_sum]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left htail (show 0 ≤ 8*M by positivity)]
  exact ⟨hcurv', by change 100*k*(C-B) ≤ B; linarith only [hinc',hB]⟩

/-- Exact connection between the normalized curvature budgets and the
literal public numerator. Only the two analytic bounds are hypotheses. -/
theorem source_edge_of_scaled_budgets (n k : ℕ) (hn : 48 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hcurv : 7*(k : ℚ)*
      (((n : ℚ)*((numB n).coeff (k-1) : ℚ)/(k : ℚ))+
       (((k : ℚ)+1)*((numB n).coeff (k+1) : ℚ)/(n : ℚ))-
       2*((numB n).coeff k : ℚ)) ≤ ((numB n).coeff k : ℚ))
    (hinc : 100*(k : ℚ)*
      ((((k : ℚ)+1)*((numB n).coeff (k+1) : ℚ)/(n : ℚ))-
       ((numB n).coeff k : ℚ)) ≤ ((numB n).coeff k : ℚ)) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1) < ((numB n).coeff k)^2 ∧
      PowerConcaveAt (2*(n : ℤ)-1) ((numB n).coeff (k-1))
        ((numB n).coeff k) ((numB n).coeff (k+1)) := by
  let a : ℚ := ((numB n).coeff (k-1) : ℚ)
  let b : ℚ := ((numB n).coeff k : ℚ)
  let c : ℚ := ((numB n).coeff (k+1) : ℚ)
  let u : ℚ := (n : ℚ)*a/(k : ℚ)
  let v : ℚ := ((k : ℚ)+1)*c/(n : ℚ)
  have hcwin := center_window n hn
  have hshape := numB_shape n (by omega)
  have ha : 0 ≤ a := by dsimp [a]; exact_mod_cast numB_nonneg n (k-1)
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast numB_coeff_pos n (by omega) k (by omega)
  have hc : 0 ≤ c := by dsimp [c]; exact_mod_cast numB_nonneg n (k+1)
  have hab : a ≤ b := by
    dsimp [a,b]
    have h := hshape.mono (k-1) (by omega)
    rw [show k-1+1=k by omega] at h
    exact_mod_cast h
  have hnq : 0 < (n : ℚ) := by exact_mod_cast (show 0<n by omega)
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0<k by omega)
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hnq.le ha) hkq.le
  have hv : 0 ≤ v := div_nonneg (mul_nonneg (by linarith) hc) hnq.le
  have hprod : (k : ℚ)*(u*v)=((k : ℚ)+1)*(a*c) := by
    dsimp [u,v]
    field_simp [hnq.ne',hkq.ne']
  have hright : (n : ℚ)*v=((k : ℚ)+1)*c := by
    dsimp [v]
    field_simp [hnq.ne']
  have h := large_edge_transfer (n : ℚ) (k : ℚ) a b c u v
    (by exact_mod_cast (show 2≤n by omega)) (by exact_mod_cast hk)
    ha hb hc hab hu hv hprod hright hcurv hinc
  constructor
  · dsimp [a,b,c] at h
    exact_mod_cast h.1
  · unfold PowerConcaveAt
    dsimp [a,b,c] at h
    exact_mod_cast h.2

end Swarm.BBFM7.QuadraticEdge

#print axioms Swarm.BBFM7.QuadraticEdge.shiftedDeficit_budget
#print axioms Swarm.BBFM7.QuadraticEdge.finite_shift_assembly
#print axioms Swarm.BBFM7.QuadraticEdge.source_edge_of_scaled_budgets
