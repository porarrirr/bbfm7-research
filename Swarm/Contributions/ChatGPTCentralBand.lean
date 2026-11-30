import BBFM.Binary.GeometricShape

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.ChatGPTCentralBand
noncomputable section
set_option maxHeartbeats 0

/-- The binomial first difference multiplied by its positive scale r+1. -/
def E (r j : ℕ) : ℤ :=
  ((r : ℤ) + 1 - 2 * (j : ℤ)) * ((r+1).choose j : ℤ)

def N (T x : ℤ) : ℤ := (T+x)*(x-1)
def D (T x : ℤ) : ℤ := (T-x)*(x+1)

lemma scaled_firstDifference (r j : ℕ) :
    ((r : ℤ)+1) * firstDifference ((1+X : ℤ[X])^r) (j : ℤ) = E r j := by
  cases j with
  | zero => norm_num [E, firstDifference, intCoeff, coeff_one_add_X_pow]
  | succ j =>
    rw [firstDifference_nat _ _ (by omega), coeff_one_add_X_pow, coeff_one_add_X_pow]
    have h := Nat.add_one_mul_choose_eq r j
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at h'
    have hp := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_succ r j)
    push_cast at hp
    have hp' := congrArg (fun x : ℤ => ((r : ℤ)+1)*x) hp
    unfold E
    push_cast
    nlinarith only [h', hp']

lemma E_nonneg (r j : ℕ) (hj : 2*j ≤ r+1) : 0 ≤ E r j := by
  unfold E
  exact mul_nonneg (by omega) (by positivity)

lemma E_ratio (r j : ℕ) (hj : j ≤ r+1) :
    D ((r : ℤ)+2) ((r : ℤ)-2*(j : ℤ)) * E r (j+1) =
    N ((r : ℤ)+2) ((r : ℤ)-2*(j : ℤ)) * E r j := by
  have h := Nat.choose_succ_right_eq (r+1) j
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast [Nat.cast_sub hj] at h'
  have h'' := congrArg (fun z : ℤ =>
    2*((r : ℤ)-2*(j : ℤ)+1)*((r : ℤ)-2*(j : ℤ)-1)*z) h'
  unfold E N D
  push_cast
  nlinarith only [h'']

lemma D_pos (T x : ℤ) (hx : 1 ≤ x) (hxt : x < T) : 0 < D T x := by
  unfold D
  exact mul_pos (by omega) (by omega)

lemma N_nonneg (T x : ℤ) (hT : 1 ≤ T) (hx : 1 ≤ x) : 0 ≤ N T x := by
  unfold N
  exact mul_nonneg (by omega) (by omega)

lemma single_budget (T x : ℤ) (h : x^2 ≤ T) : N T x ≤ D T x := by
  unfold N D
  nlinarith only [h]

/-- The product comparison is an exact polynomial identity: the difference
is 2(T-xy)(T-1)(x+y). -/
lemma paired_budget (T x y : ℤ) (hT : 1 ≤ T) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : x*y ≤ T) : N T x * N T y ≤ D T x * D T y := by
  unfold N D
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ T-1 by omega)) (show 0 ≤ x+y by omega)
  nlinarith only [h]

lemma single_step (T x L R : ℤ) (hx : 1 ≤ x) (hxt : x < T)
    (hsq : x^2 ≤ T) (hL : 0 ≤ L)
    (h : D T x * R = N T x * L) : R ≤ L := by
  have hle := mul_le_mul_of_nonneg_right (single_budget T x hsq) hL
  apply le_of_mul_le_mul_left _ (D_pos T x hx hxt)
  nlinarith only [h, hle]

lemma paired_step (T x y L M R S : ℤ)
    (hT : 1 ≤ T) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxt : x < T) (hyt : y < T) (hxy : x*y ≤ T)
    (hL : 0 ≤ L) (hRM : R ≤ M)
    (h1 : D T x * M = N T x * L)
    (h2 : D T y * S = N T y * R) : S ≤ L := by
  have hDx := D_pos T x hx hxt
  have hDy := D_pos T y hy hyt
  have hA := N_nonneg T y hT hy
  have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRM hA) hDx.le
  have hh1 := congrArg (fun z : ℤ => N T y*z) h1
  have hh2 := congrArg (fun z : ℤ => D T x*z) h2
  have hbudget := mul_le_mul_of_nonneg_right (paired_budget T x y hT hx hy hxy) hL
  apply le_of_mul_le_mul_left _ (mul_pos hDx hDy)
  nlinarith only [hstep, hh1, hh2, hbudget]

lemma index_budget (t s : ℕ) (hs : 1 ≤ s) (hT : 4*s^2 ≤ 2*t+2) :
    2*s ≤ t+1 := by
  have hz : 4*(s : ℤ)^2 ≤ 2*(t : ℤ)+2 := by exact_mod_cast hT
  have hm := mul_nonneg (show 0 ≤ (s : ℤ) by positivity) (show 0 ≤ (s : ℤ)-1 by omega)
  exact_mod_cast (show 2*(s : ℤ) ≤ (t : ℤ)+1 by nlinarith only [hz,hm])

/-- The two binomial derivatives, at equal distances around t+1/2-s,
are ordered correctly for every short layer. -/
theorem E_compare (t s w : ℕ) (hs : 1 ≤ s) (hT : 4*s^2 ≤ 2*t+2)
    (hw : w < s) :
    E (2*t) (t-s+w+1) ≤ E (2*t) (t-s-w) := by
  have hcap := index_budget t s hs hT
  have hTz : 4*(s : ℤ)^2 ≤ 2*(t : ℤ)+2 := by exact_mod_cast hT
  have hlarge : 4*(s : ℤ) ≤ 2*(t : ℤ)+2 := by
    nlinarith only [hTz, mul_nonneg (show 0 ≤ (s : ℤ) by positivity)
      (show 0 ≤ (s : ℤ)-1 by omega)]
  induction w with
  | zero =>
    let j : ℕ := t-s
    have hr := E_ratio (2*t) j (by dsimp [j]; omega)
    have hx : ((2*t : ℕ) : ℤ)-2*(j : ℤ) = 2*(s : ℤ) := by dsimp [j]; omega
    rw [hx] at hr
    push_cast at hr
    have hh := single_step (2*(t : ℤ)+2) (2*(s : ℤ))
      (E (2*t) j) (E (2*t) (j+1)) (by omega) (by omega)
      (by nlinarith only [hTz]) (E_nonneg _ _ (by dsimp [j]; omega)) hr
    simpa only [j, Nat.add_zero, Nat.sub_zero] using hh
  | succ w ih =>
    let a : ℕ := t-s-(w+1)
    let b : ℕ := t-s+w+1
    let x : ℤ := 2*(s : ℤ)+2*(w : ℤ)+2
    let y : ℤ := 2*(s : ℤ)-2*(w : ℤ)-2
    have hleft : a+1=t-s-w := by dsimp [a]; omega
    have hright : b+1=t-s+(w+1)+1 := by dsimp [b]; omega
    have hprev : E (2*t) b ≤ E (2*t) (a+1) := by
      rw [hleft]
      exact ih (by omega)
    have hax : ((2*t : ℕ) : ℤ)-2*(a : ℤ) = x := by dsimp [a,x]; omega
    have hby : ((2*t : ℕ) : ℤ)-2*(b : ℤ) = y := by dsimp [b,y]; omega
    have ha := E_ratio (2*t) a (by dsimp [a]; omega)
    have hb := E_ratio (2*t) b (by dsimp [b]; omega)
    rw [hax] at ha
    rw [hby] at hb
    push_cast at ha hb
    have hxy : x*y ≤ 2*(t : ℤ)+2 := by
      dsimp [x,y]
      nlinarith only [hTz, sq_nonneg ((w : ℤ)+1)]
    have hcmp := paired_step (2*(t : ℤ)+2) x y
      (E (2*t) a) (E (2*t) (a+1)) (E (2*t) b) (E (2*t) (b+1))
      (by omega) (by dsimp [x]; omega) (by dsimp [y]; omega)
      (by dsimp [x]; omega) (by dsimp [y]; omega) hxy
      (E_nonneg _ _ (by dsimp [a]; omega)) hprev ha hb
    rw [hright] at hcmp
    exact hcmp

lemma binomial_shape (r : ℕ) : HasShape ((1+X : ℤ[X])^r) r := by
  have h : HasShape (1 : ℤ[X]) 0 := by
    constructor
    · intro k hk
      simp [coeff_one, show k ≠ 0 by omega]
    · intro k hk
      have he : k=0 := by omega
      subst k
      rfl
    · intro k
      by_cases hk : k=0 <;> simp [coeff_one,hk]
    · intro k hk
      omega
  simpa using binomial_mul_shape (1 : ℤ[X]) 0 r h

theorem binomial_difference_compare (t s w : ℕ)
    (hs : 1 ≤ s) (hT : 4*s^2 ≤ 2*t+2) :
    firstDifference ((1+X : ℤ[X])^(2*t)) ((t : ℤ)-s+w+1) ≤
      firstDifference ((1+X : ℤ[X])^(2*t)) ((t : ℤ)-s-w) := by
  by_cases hw : w < s
  · have hcap := index_budget t s hs hT
    have ha : (t : ℤ)-s-w = ((t-s-w : ℕ) : ℤ) := by omega
    have hb : (t : ℤ)-s+w+1 = ((t-s+w+1 : ℕ) : ℤ) := by omega
    rw [ha,hb]
    have h := E_compare t s w hs hT hw
    rw [← scaled_firstDifference, ← scaled_firstDifference] at h
    exact le_of_mul_le_mul_left h (by positivity)
  · let B : ℤ[X] := (1+X)^(2*t)
    have hshape : HasShape B (2*t) := binomial_shape _
    have hl := intCoeff_mono B (2*t) hshape ((t : ℤ)-s-w-1) (by omega)
    rw [show (t : ℤ)-s-w-1+1=(t : ℤ)-s-w by ring] at hl
    have hr := intCoeff_upper_mono B (2*t) hshape ((t : ℤ)-s+w) (by omega)
    change firstDifference B _ ≤ firstDifference B _
    unfold firstDifference
    rw [show (t : ℤ)-s+w+1-1=(t : ℤ)-s+w by ring]
    omega

theorem binomial_layer_curvature (t s w : ℕ) (hs : 1 ≤ s)
    (hT : 4*s^2 ≤ 2*t+2) :
    0 ≤ curvature (uniform (2*w+1) * (1+X)^(2*t)) ((t : ℤ)+w-s) := by
  rw [uniform_curvature,
    show (t : ℤ)+w-s-((2*w+1 : ℕ) : ℤ)+1=(t : ℤ)-s-w by push_cast; ring,
    show (t : ℤ)+w-s+1=(t : ℤ)-s+w+1 by ring]
  exact sub_nonneg.mpr (binomial_difference_compare t s w hs hT)

def centralLayer (P : ℤ[X]) (c i : ℕ) : ℤ[X] :=
  C (firstDifference P (i : ℤ)) * (X^i * uniform (2*(c-i)+1))

lemma centralLayer_coeff (P : ℤ[X]) (c i k : ℕ) (hi : i ≤ c) :
    (centralLayer P c i).coeff k =
      if i ≤ k ∧ k ≤ 2*c-i then firstDifference P (i : ℤ) else 0 := by
  rw [centralLayer, coeff_C_mul, coeff_X_pow_mul']
  by_cases hik : i ≤ k
  · rw [ite_eq_left hik, uniform_coeff]
    by_cases hk : k ≤ 2*c-i
    · rw [ite_eq_left (by omega : k-i<2*(c-i)+1), ite_eq_left ⟨hik,hk⟩, mul_one]
    · rw [ite_eq_right (by omega : ¬ k-i<2*(c-i)+1),
        ite_eq_right (fun h => hk h.2), mul_zero]
  · rw [ite_eq_right hik, ite_eq_right (fun h => hik h.1), mul_zero]

lemma sum_firstDifferences (P : ℤ[X]) (k : ℕ) :
    (∑ i ∈ range (k+1), firstDifference P (i : ℤ)) = P.coeff k := by
  induction k with
  | zero => simp [firstDifference,intCoeff]
  | succ k ih =>
    rw [sum_range_succ, ih, firstDifference_nat _ _ (by omega), Nat.add_sub_cancel]
    ring

/-- A symmetric polynomial is a sum of centered interval layers. Its shape
makes every layer weight nonnegative. -/
theorem layer_decomposition (P : ℤ[X]) (c : ℕ) (h : HasShape P (2*c)) :
    P = ∑ i ∈ range (c+1), centralLayer P c i := by
  let Q : ℤ[X] := ∑ i ∈ range (c+1), centralLayer P c i
  have hlo (k : ℕ) (hk : k ≤ c) : Q.coeff k = P.coeff k := by
    change (∑ i ∈ range (c+1), centralLayer P c i).coeff k = _
    rw [finsetSum_coeff]
    have hsum : (∑ i ∈ range (k+1), (centralLayer P c i).coeff k) =
        ∑ i ∈ range (c+1), (centralLayer P c i).coeff k := by
      apply sum_subset (range_mono (by omega : k+1 ≤ c+1))
      intro i hi hnot
      have hi' := mem_range.mp hi
      have hnot' : ¬ i ≤ k := fun hik => hnot (mem_range.mpr (by omega))
      rw [centralLayer_coeff _ _ _ _ (by omega), ite_eq_right (fun hh => hnot' hh.1)]
    rw [← hsum, ← sum_firstDifferences P k]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [centralLayer_coeff _ _ _ _ (by omega), ite_eq_left (by omega)]
  have hsym (k : ℕ) (hk : k ≤ 2*c) : Q.coeff k = Q.coeff (2*c-k) := by
    change (∑ i ∈ range (c+1), centralLayer P c i).coeff k =
      (∑ i ∈ range (c+1), centralLayer P c i).coeff (2*c-k)
    rw [finsetSum_coeff, finsetSum_coeff]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [centralLayer_coeff _ _ _ _ (by omega), centralLayer_coeff _ _ _ _ (by omega)]
    have he : (i ≤ k ∧ k ≤ 2*c-i) ↔ (i ≤ 2*c-k ∧ 2*c-k ≤ 2*c-i) := by omega
    simp only [he]
  change P=Q
  ext k
  by_cases hk : k ≤ c
  · exact (hlo k hk).symm
  · by_cases hd : k ≤ 2*c
    · rw [h.symm k hd, hsym k hd]
      exact (hlo _ (by omega)).symm
    · rw [h.support k (by omega)]
      change 0 = (∑ i ∈ range (c+1), centralLayer P c i).coeff k
      rw [finsetSum_coeff]
      symm
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      rw [centralLayer_coeff _ _ _ _ (by omega), ite_eq_right (by omega)]

lemma intCoeff_C_mul_local (a : ℤ) (P : ℤ[X]) (z : ℤ) :
    intCoeff (C a*P) z = a*intCoeff P z := by
  unfold intCoeff
  split_ifs <;> simp

lemma curvature_scale_shift (a : ℤ) (P : ℤ[X]) (i : ℕ) (z : ℤ) :
    curvature (C a*(X^i*P)) z = a*curvature P (z-i) := by
  simp only [curvature,intCoeff_C_mul_local,intCoeff_X_pow_mul]
  rw [show z-1-(i : ℤ)=z-i-1 by ring, show z+1-(i : ℤ)=z-i+1 by ring]
  ring

lemma curvature_sum {ι : Type*} (s : Finset ι) (F : ι → ℤ[X]) (z : ℤ) :
    curvature (∑ i ∈ s, F i) z = ∑ i ∈ s, curvature (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [curvature,intCoeff]
  | @insert i s hi ih => simp only [sum_insert hi,curvature_add,ih]

/-- Generic binomial smoothing gives arithmetic concavity throughout the
band 4s² ≤ 2t+2. The bound is already sharp for the constant polynomial. -/
theorem binomial_central_band (P : ℤ[X]) (c t s : ℕ)
    (h : HasShape P (2*c)) (hs : 1 ≤ s) (hT : 4*s^2 ≤ 2*t+2) :
    0 ≤ curvature ((1+X)^(2*t)*P) ((c : ℤ)+t-s) := by
  rw [layer_decomposition P c h, mul_sum, curvature_sum]
  apply sum_nonneg
  intro i hi
  have hi' : i ≤ c := by have := mem_range.mp hi; omega
  have he : (1+X)^(2*t)*centralLayer P c i =
      C (firstDifference P (i : ℤ)) *
        (X^i*(uniform (2*(c-i)+1)*(1+X)^(2*t))) := by unfold centralLayer; ring
  rw [he, curvature_scale_shift,
    show (c : ℤ)+t-s-i=(t : ℤ)+((c-i : ℕ) : ℤ)-s by omega]
  have hm := intCoeff_mono P (2*c) h ((i : ℤ)-1) (by omega)
  rw [show (i : ℤ)-1+1=i by ring] at hm
  have hfd : 0 ≤ firstDifference P (i : ℤ) := sub_nonneg.mpr hm
  exact mul_nonneg hfd (binomial_layer_curvature t s (c-i) hs hT)

theorem source_smoothing_band (m s : ℕ) (hm : 49 ≤ m)
    (hs : 1 ≤ s) (hT : 4*s^2 ≤ 2*m+2) :
    0 ≤ curvature ((1+X)^(2*m+2)*(numB (m+1)).comp (X^2))
      ((center (2*m+2) : ℤ)-s) := by
  let Q : ℤ[X] := (1+X)^2*(numB (m+1)).comp (X^2)
  let c : ℕ := 2*center (m+1)+1
  have hQ := binomial_comp_square_shape (numB (m+1)) (2*center (m+1)) 2
    (by omega) (numB_shape (m+1) (by omega))
  have he : 2*(2*center (m+1))+2 = 2*c := by dsimp [c]; omega
  simp only [he] at hQ
  have hb := binomial_central_band Q c m s hQ hs hT
  have hc := center_double (m+1)
  rw [show 2*(m+1)=2*m+2 by omega] at hc
  have harg : (c : ℤ)+m-s=(center (2*m+2) : ℤ)-s := by dsimp [c]; omega
  have hprod : (1+X)^(2*m+2)*(numB (m+1)).comp (X^2) = (1+X)^(2*m)*Q := by
    simp only [Q,pow_add,mul_assoc]
  rw [hprod]
  rwa [harg] at hb

/-- Unconditional source inequalities on an expanding band whenever the
dyadic jump covers the requested offset. -/
theorem even_central_band (m s k : ℕ) (hm : 49 ≤ m)
    (hs : 1 ≤ s) (hT : 4*s^2 ≤ 2*m+2)
    (hjump : s+1 ≤ jumpLength m) (hk : k+s=center (2*m+2)) :
    (numB (2*m+2)).coeff (k-1)*(numB (2*m+2)).coeff (k+1) ≤
      (numB (2*m+2)).coeff k ^ 2 := by
  have hc := center_step m
  have hw := center_window (2*m+2) (by omega)
  have hq := jumpLength_le m
  have hk0 : 1 ≤ k := by omega
  have hg := source_geometric_central_concavity m hm k (by omega) (by omega)
  have hb := source_smoothing_band m s hm hs hT
  rw [show (center (2*m+2) : ℤ)-(s : ℤ)=(k : ℤ) by omega] at hb
  have hcurv : 0 ≤ curvature (numB (2*m+2)) (k : ℤ) := by
    rw [numB_even_recurrence,curvature_add]
    exact add_nonneg hg hb
  apply concavity_implies_turan _ _ _ (numB_nonneg _ _) (numB_nonneg _ _)
  dsimp only [curvature] at hcurv
  rw [show (k : ℤ)-1=((k-1 : ℕ) : ℤ) by omega,
    show (k : ℤ)+1=((k+1 : ℕ) : ℤ) by omega,
    intCoeff_nat,intCoeff_nat,intCoeff_nat] at hcurv
  omega

end
end Swarm.ChatGPTCentralBand
