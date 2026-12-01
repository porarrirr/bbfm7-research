import Swarm.Contributions.BBFM7TiltedUniformLoss

/-!
Literal first-deficiency payments for the central three-uniform route.
Unlike the abstract normalized convolution bound, the factor and residual
here are coefficients of the actual tilted Bernoulli path polynomial.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss

noncomputable section

def Nonneg (P : ℝ[X]) : Prop := ∀ k : ℕ, 0 ≤ P.coeff k
def mass : ℝ[X] →+* ℝ := Polynomial.eval₂RingHom (RingHom.id ℝ) 1

@[simp] lemma mass_C (x : ℝ) : mass (C x) = x := by
  change (C x : ℝ[X]).eval₂ (RingHom.id ℝ) 1 = x
  simp

@[simp] lemma mass_X : mass (X : ℝ[X]) = 1 := by
  change (X : ℝ[X]).eval₂ (RingHom.id ℝ) 1 = 1
  simp

lemma mass_coeff (P : ℝ[X]) :
    mass P = ∑ i ∈ P.support, P.coeff i := by
  change P.eval₂ (RingHom.id ℝ) 1 = _
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

lemma mass_nonneg {P : ℝ[X]} (hP : Nonneg P) : 0 ≤ mass P := by
  rw [mass_coeff]
  exact sum_nonneg (fun i _ => hP i)

lemma nn_C {x : ℝ} (hx : 0 ≤ x) : Nonneg (C x) := by
  intro k
  by_cases h : k = 0
  · subst k
    simpa using hx
  · simp [coeff_C, h]

lemma nn_X : Nonneg (X : ℝ[X]) := by
  intro k
  by_cases h : k = 1
  · subst k
    simp
  · rw [Polynomial.coeff_X_of_ne_one h]

lemma nn_one : Nonneg (1 : ℝ[X]) := by
  simpa using nn_C (show (0:ℝ) ≤ 1 by norm_num)

lemma nn_add {P Q : ℝ[X]} (hP : Nonneg P) (hQ : Nonneg Q) : Nonneg (P+Q) := by
  intro k
  rw [coeff_add]
  exact add_nonneg (hP k) (hQ k)

lemma nn_mul {P Q : ℝ[X]} (hP : Nonneg P) (hQ : Nonneg Q) : Nonneg (P*Q) := by
  intro k
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hP i.1) (hQ i.2))

lemma nn_pow {P : ℝ[X]} (hP : Nonneg P) (n : ℕ) : Nonneg (P^n) := by
  induction n with
  | zero => simpa using nn_one
  | succ n ih =>
    rw [pow_succ]
    exact nn_mul ih hP

/-- Signed coefficient extension, including all negative indices. -/
def coeffZ (P : ℝ[X]) (k : ℤ) : ℝ :=
  if 0 ≤ k then P.coeff k.toNat else 0

lemma coeffZ_sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (k : ℤ) :
    coeffZ (∑ i ∈ s, P i) k = ∑ i ∈ s, coeffZ (P i) k := by
  by_cases hk : 0 ≤ k
  · simp [coeffZ, hk, Polynomial.finsetSum_coeff]
  · simp [coeffZ, hk]

lemma coeffZ_C_mul (a : ℝ) (P : ℝ[X]) (k : ℤ) :
    coeffZ (C a * P) k = a * coeffZ P k := by
  by_cases hk : 0 ≤ k <;> simp [coeffZ, hk, coeff_C_mul]

lemma coeffZ_shift (P : ℝ[X]) (j : ℕ) (k : ℤ) :
    coeffZ (P * X^j) k = coeffZ P (k-(j:ℤ)) := by
  by_cases hk : 0 ≤ k
  · by_cases hj : (j:ℤ) ≤ k
    · have hj' : j ≤ k.toNat := by omega
      have hs : 0 ≤ k-(j:ℤ) := by omega
      have he : (k-(j:ℤ)).toNat = k.toNat-j := by omega
      simp only [coeffZ, hk, hs, ↓reduceIte, Polynomial.coeff_mul_X_pow', hj', he]
    · have hj' : ¬ j ≤ k.toNat := by omega
      have hs : ¬ 0 ≤ k-(j:ℤ) := by omega
      simp only [coeffZ, hk, hs, ↓reduceIte, Polynomial.coeff_mul_X_pow', hj']
  · have hs : ¬ 0 ≤ k-(j:ℤ) := by omega
    simp only [coeffZ, hk, hs, ↓reduceIte]

/-- Finite shifted residual convolution, without normalizing its mass. -/
theorem coeffZ_mul_residual (P R : ℝ[X]) (k : ℤ) :
    coeffZ (P*R) k = ∑ i ∈ R.support, R.coeff i * coeffZ P (k-(i:ℤ)) := by
  conv_lhs => rw [← R.sum_monomial_eq, Polynomial.sum_def]
  rw [Finset.mul_sum, coeffZ_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,
    show P*(C (R.coeff i)*X^i) = C (R.coeff i)*(P*X^i) by ring,
    coeffZ_C_mul, coeffZ_shift]

def tiltPoly (n : ℕ) (z : ℝ) : ℝ[X] :=
  ∑ i ∈ range n, C (tiltWeight n z i)*X^i

lemma mass_tiltPoly (n : ℕ) (z : ℝ) (hn : 0 < n)
    (hz : 0 < z) (hz1 : z ≤ 1) : mass (tiltPoly n z) = 1 := by
  simp only [tiltPoly, map_sum, map_mul, map_pow, mass_X, mass_C, one_pow, mul_one]
  exact tiltWeight_sum n z hn hz hz1

lemma coeffZ_tiltPoly (n : ℕ) (z : ℝ) (k : ℤ) :
    coeffZ (tiltPoly n z) k = tiltMask n z k := by
  by_cases hk : 0 ≤ k
  · simp only [coeffZ, tiltMask, hk, ↓reduceIte, tiltPoly, Polynomial.finsetSum_coeff]
    by_cases h : k.toNat < n
    · rw [Finset.sum_eq_single k.toNat]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro j _ hj
        simp [coeff_C_mul, coeff_X_pow, Ne.symm hj]
      · intro hh
        exact (hh (mem_range.mpr h)).elim
    · have hz : tiltWeight n z k.toNat = 0 := by simp [tiltWeight, h]
      rw [hz]
      apply sum_eq_zero
      intro j hj
      have hh : j ≠ k.toNat := by
        have := mem_range.mp hj
        omega
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hh]
  · simp [coeffZ, tiltMask, hk]

lemma coeffZ_mul_tilt (P : ℝ[X]) (n : ℕ) (z : ℝ) (k : ℤ) :
    coeffZ (P*tiltPoly n z) k =
      weighted n (tiltWeight n z) (coeffZ P) k := by
  rw [tiltPoly, Finset.mul_sum, coeffZ_sum]
  unfold weighted
  apply sum_congr rfl
  intro i _
  rw [show P*(C (tiltWeight n z i)*X^i) =
    C (tiltWeight n z i)*(P*X^i) by ring, coeffZ_C_mul, coeffZ_shift]

lemma coeffZ_cube (n : ℕ) (z : ℝ) :
    coeffZ (tiltPoly n z ^ 3) = tripleTilt n z := by
  have h1 : coeffZ (tiltPoly n z) = tiltMask n z :=
    funext (coeffZ_tiltPoly n z)
  have h2 : coeffZ (tiltPoly n z * tiltPoly n z) =
      weighted n (tiltWeight n z) (tiltMask n z) := by
    funext k
    rw [coeffZ_mul_tilt, h1]
  funext k
  rw [show tiltPoly n z ^ 3 = (tiltPoly n z * tiltPoly n z)*tiltPoly n z by ring]
  simpa only [tripleTilt, h2] using
    coeffZ_mul_tilt (tiltPoly n z * tiltPoly n z) n z k

lemma mask_peak (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z)
    (hz1 : z ≤ 1) (k : ℤ) : tiltMask n z k ≤ tiltWeight n z 0 := by
  unfold tiltMask
  split
  · exact tiltWeight_mono n z hn hz hz1 (Nat.zero_le _)
  · exact tiltWeight_nonneg n z hn hz hz1 0

lemma weighted_peak (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z)
    (hz1 : z ≤ 1) (f : ℤ → ℝ) (H : ℝ) (hf : ∀ k, f k ≤ H) (k : ℤ) :
    weighted n (tiltWeight n z) f k ≤ H := by
  unfold weighted
  calc
    _ ≤ ∑ i ∈ range n, tiltWeight n z i * H :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf _)
        (tiltWeight_nonneg n z hn hz hz1 i))
    _ = H := by rw [← sum_mul, tiltWeight_sum n z hn hz hz1, one_mul]

lemma triple_peak (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z)
    (hz1 : z ≤ 1) (k : ℤ) :
    tripleTilt n z k ≤ 1/((n:ℝ)*z^n) := by
  have h : tripleTilt n z k ≤ tiltWeight n z 0 := by
    unfold tripleTilt
    apply weighted_peak n z hn hz hz1
    intro t
    exact weighted_peak n z hn hz hz1 _ _ (mask_peak n z hn hz hz1) t
  exact h.trans (tiltWeight_peak n z hn hz hz1)

/-- A polynomial with three normalized tilted masks pays the actual
unnormalized residual mass, even if that mass is zero. -/
theorem polynomial_payment (R : ℝ[X]) (hR : Nonneg R) (n : ℕ) (z : ℝ)
    (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1) (k : ℤ) :
    let F := tiltPoly n z ^ 3 * R
    |second (coeffZ F) k| ≤ mass F * (4 / (((n:ℝ)*z^n)^3)) ∧
      coeffZ F k ≤ mass F * (1 / ((n:ℝ)*z^n)) := by
  let F := tiltPoly n z ^ 3 * R
  have hm : mass F = mass R := by
    simp [F, map_mul, map_pow, mass_tiltPoly n z hn hz hz1]
  have he : coeffZ F = fun t => ∑ i ∈ R.support,
      R.coeff i * tripleTilt n z (t-(i:ℤ)) := by
    funext t
    dsimp only [F]
    rw [coeffZ_mul_residual, coeffZ_cube]
  change |second (coeffZ F) k| ≤ _ ∧ coeffZ F k ≤ _
  rw [hm, he]
  constructor
  · have hc := mixture_curvature R.support R.coeff
      (fun _ => 4 / (((n:ℝ)*z^n)^3))
      (fun i t => tripleTilt n z (t-(i:ℤ))) k (fun i _ => hR i)
      (by
        intro i _
        have hs : second (fun t => tripleTilt n z (t-(i:ℤ))) k =
            second (tripleTilt n z) (k-(i:ℤ)) := by
          simp only [second,
            show k-1-(i:ℤ) = k-(i:ℤ)-1 by ring,
            show k+1-(i:ℤ) = k-(i:ℤ)+1 by ring]
        rw [hs]
        exact tripleTilt_curvature n z hn hz hz1 _)
    rwa [← sum_mul, ← mass_coeff] at hc
  · calc
      _ ≤ ∑ i ∈ R.support, R.coeff i * (1 / ((n:ℝ)*z^n)) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (triple_peak n z hn hz hz1 _) (hR i))
      _ = _ := by rw [← sum_mul, ← mass_coeff]

/-- Actual binary mask product and arbitrary positive suffix. -/
def geom (T : ℝ[X]) (n : ℕ) : ℝ[X] := ∑ j ∈ range n, T^j

lemma geom_double (T : ℝ[X]) (n : ℕ) :
    geom T (2*n) = geom T n * (1+T^n) := by
  rw [show 2*n=n+n by omega, geom, sum_range_add]
  simp only [pow_add, ← mul_sum, geom]
  ring

def dyadic (T : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | i+1 => dyadic T i * (1+T^(2^i))

lemma dyadic_geom (T : ℝ[X]) (i : ℕ) : dyadic T i = geom T (2^i) := by
  induction i with
  | zero => simp [dyadic, geom]
  | succ i ih =>
    rw [dyadic, ih, pow_succ, mul_comm (2^i) 2, geom_double]

lemma geom_normalized (n : ℕ) (z : ℝ) (hn : 0 < n)
    (hz : 0 < z) (hz1 : z ≤ 1) :
    geom (C z*X) n = C (tiltMass n z)*tiltPoly n z := by
  have hm := tiltMass_pos n z hn hz hz1
  rw [geom, tiltPoly, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hh : tiltMass n z * tiltWeight n z j = z^j := by
    simp only [tiltWeight, mem_range.mp hj, ↓reduceIte]
    field_simp [hm.ne']
  rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, hh]

def path (T : ℝ[X]) (s l : ℕ → ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => path T s l n * ((1+T^(2^n))^(s n) * (1+T^(2*2^n))^(l n))

lemma path_nn (T : ℝ[X]) (hT : Nonneg T) (s l : ℕ → ℕ) (n : ℕ) :
    Nonneg (path T s l n) := by
  induction n with
  | zero => exact nn_one
  | succ n ih =>
    exact nn_mul ih (nn_mul (nn_pow (nn_add nn_one (nn_pow hT _)) _)
      (nn_pow (nn_add nn_one (nn_pow hT _)) _))

lemma extract_prefix (T : ℝ[X]) (s l : ℕ → ℕ) (i : ℕ)
    (hs : ∀ j < i, 3 ≤ s j) :
    path T s l i = dyadic T i ^ 3 * path T (fun j => s j-3) l i := by
  induction i with
  | zero => simp [path, dyadic]
  | succ i ih =>
    have he : (1+T^(2^i))^(s i) =
        (1+T^(2^i))^3 * (1+T^(2^i))^(s i-3) := by
      rw [← pow_add, show 3+(s i-3)=s i by have := hs i (by omega); omega]
    simp only [path, dyadic, mul_pow]
    rw [ih (fun j hj => hs j (by omega)), he]
    ring

/-- Later levels need no singleton-count hypothesis. Once three masks
have been extracted from a prefix, any number of subsequent factors
merely extend the nonnegative residual. -/
theorem prefix_factor (T : ℝ[X]) (hT : Nonneg T) (s l : ℕ → ℕ) (i n : ℕ)
    (hi : i ≤ n) (hs : ∀ j < i, 3 ≤ s j) :
    ∃ R : ℝ[X], Nonneg R ∧ path T s l n = dyadic T i ^ 3 * R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction d with
  | zero =>
    refine ⟨path T (fun j => s j-3) l i, path_nn T hT _ _ _, ?_⟩
    simpa using extract_prefix T s l i hs
  | succ d ih =>
    obtain ⟨R,hR,he⟩ := ih
    let B := (1+T^(2^(i+d)))^(s (i+d)) * (1+T^(2*2^(i+d)))^(l (i+d))
    have hB : Nonneg B := nn_mul (nn_pow (nn_add nn_one (nn_pow hT _)) _)
      (nn_pow (nn_add nn_one (nn_pow hT _)) _)
    refine ⟨R*B, nn_mul hR hB, ?_⟩
    rw [show i+(d+1)=i+d+1 by omega, path, he]
    change (dyadic T i^3*R)*B = dyadic T i^3*(R*B)
    exact mul_assoc _ _ _

/-- A literal path and a positive coarse suffix have the required
normalized factor at the exact first-deficiency width. -/
theorem normalized_prefix_factor (z : ℝ) (s l : ℕ → ℕ) (i n : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hi : i ≤ n)
    (hs : ∀ j < i, 3 ≤ s j) (Q : ℝ[X]) (hQ : Nonneg Q) :
    ∃ R : ℝ[X], Nonneg R ∧
      path (C z*X) s l n * Q = tiltPoly (2^i) z^3 * R := by
  obtain ⟨R,hR,he⟩ := prefix_factor (C z*X) (nn_mul (nn_C hz.le) nn_X) s l i n hi hs
  have hW : 0 < (2:ℕ)^i := by positivity
  have hm := tiltMass_pos _ z hW hz hz1
  rw [dyadic_geom, geom_normalized _ z hW hz hz1] at he
  refine ⟨C (tiltMass (2^i) z)^3*R*Q,
    nn_mul (nn_mul (nn_pow (nn_C hm.le) _) hR) hQ, ?_⟩
  rw [he]
  ring

/-- Literal source exponents, with up to two root unit deletions.
The first deficient index itself and all later indices are unrestricted.
The width is 2^i, not the full central width 2^n. This includes i=0. -/
theorem literal_first_deficiency (m j : ℕ → ℕ) (i n q : ℕ)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hi : i ≤ n) (hq : q ≤ 2)
    (hs : ∀ r < i, 6 ≤ m r ∧ j r ≤ m r ∧ m r-j r ≤ m r/2)
    (Q : ℝ[X]) (hQ : Nonneg Q) (k : ℤ) :
    let F := path (C z*X) (fun r => 2*j r - if r=0 then q else 0)
      (fun r => m r-j r) n * Q
    |second (coeffZ F) k| ≤ mass F * (4 / ((((2^i:ℕ):ℝ)*z^(2^i))^3)) ∧
      coeffZ F k ≤ mass F * (1 / (((2^i:ℕ):ℝ)*z^(2^i))) := by
  have hc (r : ℕ) (hr : r < i) : 3 ≤ 2*j r - if r=0 then q else 0 := by
    obtain ⟨hm,hj,hl⟩ := hs r hr
    split_ifs <;> omega
  obtain ⟨R,hR,he⟩ := normalized_prefix_factor z
    (fun r => 2*j r - if r=0 then q else 0) (fun r => m r-j r)
    i n hz hz1 hi hc Q hQ
  have hW : 0 < (2:ℕ)^i := by positivity
  dsimp only
  rw [he]
  exact polynomial_payment R hR (2^i) z hW hz hz1 k

#print axioms literal_first_deficiency
#print axioms polynomial_payment
#print axioms normalized_prefix_factor

end
end Swarm.BBFM7.LiteralDeficiency
