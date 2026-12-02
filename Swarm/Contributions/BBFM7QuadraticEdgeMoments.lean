import Swarm.Contributions.BBFM7QuadraticEdgeKernel

open Finset

namespace Swarm.BBFM7.QuadraticEdge

def allGrid (n : ℕ) (f : ℕ → ℚ) : ℚ := ∑ i ∈ range (n+1), f i
def evenGrid (m : ℕ) (f : ℕ → ℚ) : ℚ := ∑ j ∈ range (m+1), f (2*j)

lemma evenGrid_le_allGrid (m : ℕ) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    evenGrid m f ≤ allGrid (2*m) f := by
  induction m with
  | zero => simp [evenGrid, allGrid]
  | succ m ih =>
      unfold evenGrid allGrid at ih ⊢
      rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,
        sum_range_succ f (2*m+2), sum_range_succ f (2*m+1),
        sum_range_succ (fun j => f (2*j)) (m+1)]
      rw [show 2*m+2 = 2*(m+1) by omega]
      linarith [hf (2*m+1)]

lemma allGrid_le_two_evenGrid (m : ℕ) (f : ℕ → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hm : Monotone f) :
    allGrid (2*m) f ≤ 2*evenGrid m f := by
  induction m with
  | zero => simpa [evenGrid, allGrid] using (show f 0 ≤ 2*f 0 by linarith [hf 0])
  | succ m ih =>
      unfold evenGrid allGrid at ih ⊢
      rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,
        sum_range_succ f (2*m+2), sum_range_succ f (2*m+1),
        sum_range_succ (fun j => f (2*j)) (m+1)]
      rw [show 2*m+2 = 2*(m+1) by omega]
      linarith [hm (show 2*m+1 ≤ 2*(m+1) by omega)]

lemma fallNorm_top_mono (n s : ℕ) : Monotone (fun N => fallNorm n N s) := by
  intro a b hab
  unfold fallNorm
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have h : (a.choose s : ℚ) ≤ (b.choose s : ℚ) := by
    exact_mod_cast Nat.choose_le_choose s hab
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

lemma fallNorm_split (n N s k : ℕ) (hsk : s ≤ k) :
    fallNorm n N s * fallNorm n (N-s) (k-s) = fallNorm n N k := by
  unfold fallNorm
  rw [div_mul_div_comm, ← pow_add, show s+(k-s)=k by omega]
  congr 1
  exact_mod_cast (show N.descFactorial s * (N-s).descFactorial (k-s) = N.descFactorial k by
    rw [Nat.mul_comm, Nat.descFactorial_mul_descFactorial hsk])

def allMoment (n r : ℕ) : ℚ := allGrid n (fun N => fallNorm n N r)
def evenMoment (m r : ℕ) : ℚ := evenGrid m (fun N => fallNorm (2*m) N r)
def weightedMoment (m r : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (m+1), fallNorm (2*m) (2*j) r * w j

lemma allMoment_nonneg (n r : ℕ) : 0 ≤ allMoment n r :=
  sum_nonneg fun i _ => fallNorm_nonneg n i r

lemma weightedMoment_nonneg (m r : ℕ) (w : ℕ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ weightedMoment m r w :=
  sum_nonneg fun j _ => mul_nonneg (fallNorm_nonneg _ _ _) (hw j)

lemma evenMoment_pos (m r : ℕ) (hm : 0 < m) (hr : r ≤ 2*m) :
    0 < evenMoment m r := by
  unfold evenMoment evenGrid
  have h : 0 < fallNorm (2*m) (2*m) r := by
    unfold fallNorm
    have hp : 0 < ((2*m).descFactorial r : ℚ) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr hr)
    exact div_pos hp (by positivity)
  exact h.trans_le (single_le_sum (fun j _ => fallNorm_nonneg (2*m) (2*j) r)
    (by simp : m ∈ range (m+1)))

lemma evenMoment_le_all (m r : ℕ) :
    evenMoment m r ≤ allMoment (2*m) r :=
  evenGrid_le_allGrid m _ fun _ => fallNorm_nonneg _ _ _

lemma allMoment_le_two_even (m r : ℕ) :
    allMoment (2*m) r ≤ 2*evenMoment m r :=
  allGrid_le_two_evenGrid m _ (fun _ => fallNorm_nonneg _ _ _) (fallNorm_top_mono _ _)

lemma allMoment_eq (n r : ℕ) :
    allMoment n r = ((r.factorial : ℚ)/(n : ℚ)^r) * ((n+1).choose (r+1) : ℚ) := by
  unfold allMoment allGrid
  have he (i : ℕ) : fallNorm n i r = ((r.factorial : ℚ)/(n : ℚ)^r) * (i.choose r : ℚ) := by
    rw [fallNorm, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  simp_rw [he]
  rw [← mul_sum]
  have hs : (∑ i ∈ range (n+1), (i.choose r : ℚ)) = ((n+1).choose (r+1) : ℚ) := by
    exact_mod_cast (show (∑ i ∈ range (n+1), i.choose r) = (n+1).choose (r+1) by
      simpa using split_choose_sum n r 0)
  rw [hs]

lemma allMoment_scaled (n r : ℕ) (hn : 0 < n) :
    ((r : ℚ)+1)*allMoment n r = (n : ℚ)*fallNorm n (n+1) (r+1) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [allMoment_eq, fallNorm, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hnq]

lemma allMoment_step (n r : ℕ) (hn : 0 < n) (hr : r ≤ n) :
    ((r : ℚ)+2)*allMoment n (r+1) =
      (((r : ℚ)+1)*allMoment n r)*(1-(r : ℚ)/(n : ℚ)) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hs : n+1-(r+1)=n-r := by omega
  calc
    _ = (n : ℚ)*fallNorm n (n+1) (r+2) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        allMoment_scaled n (r+1) hn
    _ = ((n : ℚ)*fallNorm n (n+1) (r+1))*(1-(r : ℚ)/(n : ℚ)) := by
      rw [fallNorm_step n (n+1) (r+1) hn, hs, Nat.cast_sub hr]
      field_simp [hnq]
    _ = _ := by rw [← allMoment_scaled n r hn]

/-- A quantitative finite-product lower bound, with no asymptotic argument. -/
lemma allMoment_lower_factor (n s k : ℕ) (hn : 0 < n) (hsk : s ≤ k) (hkn : k ≤ n) :
    (1-(k : ℚ)^2/(n : ℚ))*(((s : ℚ)+1)*allMoment n s) ≤
      ((k : ℚ)+1)*allMoment n k := by
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  induction k generalizing s with
  | zero =>
      have he : s=0 := by omega
      subst s
      norm_num
  | succ k ih =>
      have hs0 : 0 ≤ ((s : ℚ)+1)*allMoment n s :=
        mul_nonneg (by positivity) (allMoment_nonneg n s)
      by_cases he : s=k+1
      · subst s
        have h := mul_nonneg (show 0 ≤ ((k+1 : ℕ) : ℚ)^2/(n : ℚ) by positivity) hs0
        nlinarith only [h]
      · have hs : s≤k := by omega
        have hk : k≤n := by omega
        have hq : 0 ≤ 1-(k : ℚ)/(n : ℚ) := by
          apply sub_nonneg.mpr
          apply (div_le_iff₀ hnq).2
          simpa using (show (k : ℚ) ≤ n by exact_mod_cast hk)
        have hmul := mul_le_mul_of_nonneg_right (ih s hs hk) hq
        have hpos := mul_nonneg (show 0 ≤ (k : ℚ)^2/(n : ℚ) by positivity)
          (show 0 ≤ (k : ℚ)/(n : ℚ) by positivity)
        have hpos' : 0 ≤ ((k : ℚ)+1)/(n : ℚ) := by positivity
        have hid : 1-((k : ℚ)+1)^2/(n : ℚ) =
            1-(k : ℚ)^2/(n : ℚ)-(k : ℚ)/(n : ℚ)-((k : ℚ)+1)/(n : ℚ) := by ring
        have hcomp : 1-((k : ℚ)+1)^2/(n : ℚ) ≤
            (1-(k : ℚ)^2/(n : ℚ))*(1-(k : ℚ)/(n : ℚ)) := by
          rw [hid]
          nlinarith only [hpos, hpos']
        have hcomp' := mul_le_mul_of_nonneg_right hcomp hs0
        push_cast
        rw [show (k : ℚ)+1+1=(k : ℚ)+2 by ring, allMoment_step n k hn hk]
        exact hcomp'.trans (by nlinarith only [hmul])

lemma allMoment_drop (n s k : ℕ) (hn : 0 < n) (hsk : s ≤ k) (hkn : k ≤ n)
    (hsize : 2*k*k ≤ n) :
    ((s : ℚ)+1)*allMoment n s ≤ 2*((k : ℚ)+1)*allMoment n k := by
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  have hh : 2*(k : ℚ)^2 ≤ (n : ℚ) := by
    exact_mod_cast (show 2*k^2 ≤ n by simpa [pow_two, Nat.mul_assoc] using hsize)
  have hq : (k : ℚ)^2/(n : ℚ) ≤ 1/2 := by
    apply (div_le_iff₀ hnq).2
    linarith only [hh]
  have h := allMoment_lower_factor n s k hn hsk hkn
  have hs0 : 0 ≤ ((s : ℚ)+1)*allMoment n s :=
    mul_nonneg (by positivity) (allMoment_nonneg n s)
  have hp := mul_le_mul_of_nonneg_right (show (1/2 : ℚ) ≤ 1-(k : ℚ)^2/(n : ℚ) by linarith) hs0
  nlinarith only [hp, h]

/-- Under monotone weights the ratio of lower to higher moments can only
decrease, because the falling-factorial quotient is increasing. -/
lemma weightedMoment_cross (m s k : ℕ) (w : ℕ → ℚ) (hsk : s ≤ k) (hw : Monotone w) :
    weightedMoment m s w * evenMoment m k ≤ evenMoment m s * weightedMoment m k w := by
  let q : ℕ → ℚ := fun j => fallNorm (2*m) (2*j) s
  let f : ℕ → ℚ := fun j => fallNorm (2*m) (2*j-s) (k-s)
  have hf : Monotone f := by
    intro i j hij
    exact fallNorm_top_mono _ _ (by omega : 2*i-s ≤ 2*j-s)
  have hsign (i j : ℕ) : 0 ≤ (w i-w j)*(f i-f j) := by
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw hij)) (sub_nonpos.mpr (hf hij))
    · exact mul_nonneg (sub_nonneg.mpr (hw hji)) (sub_nonneg.mpr (hf hji))
  have h := weighted_covariance (range (m+1)) q w f
    (fun j _ => fallNorm_nonneg _ _ _) (fun i _ j _ => hsign i j)
  have hqf (j : ℕ) : q j * f j = fallNorm (2*m) (2*j) k :=
    fallNorm_split _ _ _ _ hsk
  have hqwf (j : ℕ) : q j * w j * f j = fallNorm (2*m) (2*j) k * w j := by
    rw [mul_right_comm, hqf]
  simp_rw [hqwf, hqf] at h
  simpa only [weightedMoment, evenMoment, evenGrid, q] using h

/-- The first source-relevant moment budget, equation (2) in the note. -/
theorem weightedMoment_drop (m s k : ℕ) (w : ℕ → ℚ)
    (hm : 0 < m) (hsk : s ≤ k) (hkn : k ≤ 2*m) (hsize : 2*k*k ≤ 2*m)
    (hw0 : ∀ j, 0 ≤ w j) (hw : Monotone w) :
    ((s : ℚ)+1)*weightedMoment m s w ≤ 4*((k : ℚ)+1)*weightedMoment m k w := by
  have hA := allMoment_drop (2*m) s k (by omega) hsk hkn hsize
  have hE₁ := mul_le_mul_of_nonneg_left (evenMoment_le_all m s)
    (show 0 ≤ (s : ℚ)+1 by positivity)
  have hE₂ := mul_le_mul_of_nonneg_left (allMoment_le_two_even m k)
    (show 0 ≤ 2*((k : ℚ)+1) by positivity)
  have hE : ((s : ℚ)+1)*evenMoment m s ≤ 4*((k : ℚ)+1)*evenMoment m k := by
    nlinarith only [hA, hE₁, hE₂]
  have hcross := weightedMoment_cross m s k w hsk hw
  have h₁ := mul_le_mul_of_nonneg_left hcross (show 0 ≤ (s : ℚ)+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hE (weightedMoment_nonneg m k w hw0)
  have hscaled : evenMoment m k * (((s : ℚ)+1)*weightedMoment m s w) ≤
      evenMoment m k * (4*((k : ℚ)+1)*weightedMoment m k w) := by
    nlinarith only [h₁, h₂]
  exact le_of_mul_le_mul_left hscaled (evenMoment_pos m k hm hkn)

def missingSquare (n N : ℕ) : ℚ := (((n-N : ℕ) : ℚ)/(n : ℚ))^2
def allDeficit (n r : ℕ) : ℚ :=
  allGrid n (fun N => fallNorm n N r * missingSquare n N)
def evenDeficit (m r : ℕ) : ℚ :=
  evenGrid m (fun N => fallNorm (2*m) N r * missingSquare (2*m) N)
def weightedDeficit (m r : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (m+1), fallNorm (2*m) (2*j) r * w j * missingSquare (2*m) (2*j)

lemma missingSquare_anti (n : ℕ) : Antitone (missingSquare n) := by
  intro i j hij
  unfold missingSquare
  have h : ((n-j : ℕ) : ℚ) ≤ ((n-i : ℕ) : ℚ) := by
    exact_mod_cast (show n-j ≤ n-i by omega)
  have hq := div_le_div_of_nonneg_right h (show 0 ≤ (n : ℚ) by positivity)
  exact pow_le_pow_left₀ (by positivity) hq 2

lemma allDeficit_eq (n r : ℕ) :
    allDeficit n r =
      ((r.factorial : ℚ)/(n : ℚ)^r)/(n : ℚ)^2 *
        (2*((n+1).choose (r+3) : ℚ)+((n+1).choose (r+2) : ℚ)) := by
  unfold allDeficit allGrid
  have he (i : ℕ) : fallNorm n i r * missingSquare n i =
      (((r.factorial : ℚ)/(n : ℚ)^r)/(n : ℚ)^2) *
        ((i.choose r : ℚ)*((n-i : ℕ) : ℚ)^2) := by
    rw [fallNorm, missingSquare, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow]
    ring
  simp_rw [he]
  rw [← mul_sum, deficiency_square_sum]

lemma choose_next_bound (n r : ℕ) :
    ((n+1).choose (r+2) : ℚ)*((r : ℚ)+2) ≤
      (n : ℚ)*((n+1).choose (r+1) : ℚ) := by
  have he := Nat.choose_succ_right_eq (n+1) (r+1)
  have he' : ((n+1).choose (r+2) : ℚ)*((r : ℚ)+2) =
      ((n+1).choose (r+1) : ℚ)*((n-r : ℕ) : ℚ) := by
    exact_mod_cast (show (n+1).choose (r+2)*(r+2) =
      (n+1).choose (r+1)*(n-r) by
        simpa only [show n+1-(r+1)=n-r by omega] using he)
  rw [he']
  have h : ((n-r : ℕ) : ℚ) ≤ n := by exact_mod_cast Nat.sub_le n r
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ ((n+1).choose (r+1) : ℚ) by positivity)]

/-- Exact all-grid deficiency estimate with the denominators cleared. -/
lemma allDeficit_budget (n r : ℕ) (hn : 0 < n) :
    (n : ℚ)*((r : ℚ)+2)*((r : ℚ)+3)*allDeficit n r ≤
      (2*(n : ℚ)+(r : ℚ)+3)*allMoment n r := by
  let C₁ : ℚ := ((n+1).choose (r+1) : ℚ)
  let C₂ : ℚ := ((n+1).choose (r+2) : ℚ)
  let C₃ : ℚ := ((n+1).choose (r+3) : ℚ)
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have h₁ : C₂*((r : ℚ)+2) ≤ (n : ℚ)*C₁ := choose_next_bound n r
  have h₂ : C₃*((r : ℚ)+3) ≤ (n : ℚ)*C₂ := by
    have h := choose_next_bound n (r+1)
    rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] at h
    simpa only [C₃, C₂, Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℚ) + 2 = 3 by norm_num] using h
  have hh₁ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n : ℚ) by positivity)
  have hh₂ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (r : ℚ)+2 by positivity)
  have hh₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (r : ℚ)+3 by positivity)
  have hcombined : ((r : ℚ)+2)*((r : ℚ)+3)*(2*C₃+C₂) ≤
      (n : ℚ)*(2*(n : ℚ)+(r : ℚ)+3)*C₁ := by
    nlinarith only [hh₁, hh₂, hh₃]
  let z : ℚ := (r.factorial : ℚ)/(n : ℚ)^r
  have hm := mul_le_mul_of_nonneg_left hcombined (show 0 ≤ z/(n : ℚ) by dsimp [z]; positivity)
  rw [allDeficit_eq, allMoment_eq]
  change (n : ℚ)*((r : ℚ)+2)*((r : ℚ)+3)*(z/(n : ℚ)^2*(2*C₃+C₂)) ≤
    (2*(n : ℚ)+(r : ℚ)+3)*(z*C₁)
  calc
    _ = (z/(n : ℚ))*(((r : ℚ)+2)*((r : ℚ)+3)*(2*C₃+C₂)) := by
      field_simp [hnq]
    _ ≤ _ := hm
    _ = _ := by field_simp [hnq]

lemma evenDeficit_le_all (m r : ℕ) : evenDeficit m r ≤ allDeficit (2*m) r :=
  evenGrid_le_allGrid m _ fun _ => mul_nonneg (fallNorm_nonneg _ _ _) (sq_nonneg _)

lemma evenDeficit_budget (m r : ℕ) (hm : 0 < m) :
    ((2*m : ℕ) : ℚ)*((r : ℚ)+2)*((r : ℚ)+3)*evenDeficit m r ≤
      (4*((2*m : ℕ) : ℚ)+2*((r : ℚ)+3))*evenMoment m r := by
  have h₁ := mul_le_mul_of_nonneg_left (evenDeficit_le_all m r)
    (show 0 ≤ ((2*m : ℕ) : ℚ)*((r : ℚ)+2)*((r : ℚ)+3) by positivity)
  have h₂ := allDeficit_budget (2*m) r (by omega)
  have h₃ := mul_le_mul_of_nonneg_left (allMoment_le_two_even m r)
    (show 0 ≤ 2*((2*m : ℕ) : ℚ)+(r : ℚ)+3 by positivity)
  nlinarith only [h₁, h₂, h₃]

lemma weightedDeficit_cross (m r : ℕ) (w : ℕ → ℚ) (hw : Monotone w) :
    evenMoment m r * weightedDeficit m r w ≤ weightedMoment m r w * evenDeficit m r := by
  let q : ℕ → ℚ := fun j => fallNorm (2*m) (2*j) r
  let d : ℕ → ℚ := fun j => missingSquare (2*m) (2*j)
  have hd : Antitone d := by
    intro i j hij
    exact missingSquare_anti _ (by omega : 2*i ≤ 2*j)
  have hsign (i j : ℕ) : 0 ≤ (w i-w j)*(-d i- -d j) := by
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw hij)) (by linarith [hd hij])
    · exact mul_nonneg (sub_nonneg.mpr (hw hji)) (by linarith [hd hji])
  have h := weighted_covariance (range (m+1)) q w (fun j => -d j)
    (fun j _ => fallNorm_nonneg _ _ _) (fun i _ j _ => hsign i j)
  simp only [mul_neg, sum_neg_distrib] at h
  have h' : (∑ j ∈ range (m+1), q j)*(∑ j ∈ range (m+1), q j*w j*d j) ≤
      (∑ j ∈ range (m+1), q j*w j)*(∑ j ∈ range (m+1), q j*d j) := by
    nlinarith only [h]
  simpa only [evenMoment, weightedDeficit, weightedMoment, evenDeficit, evenGrid, q, d] using h'

/-- The second source-relevant moment budget, equation (3) in the note,
in a division-free form. -/
theorem weightedDeficit_budget (m r : ℕ) (w : ℕ → ℚ)
    (hm : 0 < m) (hr : r ≤ 2*m) (hw0 : ∀ j, 0 ≤ w j) (hw : Monotone w) :
    ((2*m : ℕ) : ℚ)*((r : ℚ)+2)*((r : ℚ)+3)*weightedDeficit m r w ≤
      (4*((2*m : ℕ) : ℚ)+2*((r : ℚ)+3))*weightedMoment m r w := by
  let t : ℚ := ((2*m : ℕ) : ℚ)*((r : ℚ)+2)*((r : ℚ)+3)
  let u : ℚ := 4*((2*m : ℕ) : ℚ)+2*((r : ℚ)+3)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hE : t*evenDeficit m r ≤ u*evenMoment m r := evenDeficit_budget m r hm
  have hcross := weightedDeficit_cross m r w hw
  have h₁ := mul_le_mul_of_nonneg_left hcross ht
  have h₂ := mul_le_mul_of_nonneg_right hE (weightedMoment_nonneg m r w hw0)
  have hscaled : evenMoment m r*(t*weightedDeficit m r w) ≤
      evenMoment m r*(u*weightedMoment m r w) := by
    nlinarith only [h₁, h₂]
  exact le_of_mul_le_mul_left hscaled (evenMoment_pos m r hm hr)

end Swarm.BBFM7.QuadraticEdge

#print axioms Swarm.BBFM7.QuadraticEdge.weightedMoment_drop
#print axioms Swarm.BBFM7.QuadraticEdge.weightedDeficit_budget
