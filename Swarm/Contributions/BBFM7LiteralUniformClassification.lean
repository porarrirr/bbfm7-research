import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Exact positive classification for the 131 literal fine-scale masks in #162.
The two fixed label probabilities avoid a stochastic monotonicity premise.
All products below are ordinary finite polynomials, not a coupling of lags.
-/

open Polynomial Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralUniformClassification

noncomputable section

def Nonneg (P : ℝ[X]) : Prop := ∀ k : ℕ, 0 ≤ P.coeff k

def mass : ℝ[X] →+* ℝ := Polynomial.eval₂RingHom (RingHom.id ℝ) 1

@[simp] lemma mass_C (x : ℝ) : mass (C x) = x := by
  change (C x : ℝ[X]).eval₂ (RingHom.id ℝ) 1 = x
  simp

@[simp] lemma mass_X : mass (X : ℝ[X]) = 1 := by
  change (X : ℝ[X]).eval₂ (RingHom.id ℝ) 1 = 1
  simp

lemma nn_C {x : ℝ} (hx : 0 ≤ x) : Nonneg (C x) := by
  intro k
  by_cases h : k = 0
  · subst k; simpa using hx
  · simp [coeff_C, h]

lemma nn_X : Nonneg (X : ℝ[X]) := by
  intro k
  by_cases h : k = 1
  · subst k; simp
  · simp [coeff_X, Ne.symm h]

lemma nn_zero : Nonneg (0 : ℝ[X]) := by intro k; simp
lemma nn_one : Nonneg (1 : ℝ[X]) := by simpa using nn_C (show (0:ℝ) ≤ 1 by norm_num)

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
  | succ n ih => rw [pow_succ]; exact nn_mul ih hP

def weighted (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range n, C (f j) * X^j

lemma nn_weighted (n : ℕ) (f : ℕ → ℝ) (hf : ∀ j < n, 0 ≤ f j) :
    Nonneg (weighted n f) := by
  intro k
  rw [weighted, Polynomial.finsetSum_coeff]
  exact sum_nonneg (fun j hj => nn_mul (nn_C (hf j (mem_range.mp hj))) (nn_pow nn_X j) k)

lemma mass_weighted (n : ℕ) (f : ℕ → ℝ) :
    mass (weighted n f) = ∑ j ∈ range n, f j := by
  simp [weighted, map_sum, map_mul, map_pow]

lemma weighted_add (n : ℕ) (f g : ℕ → ℝ) :
    weighted n (fun j => f j+g j) = weighted n f + weighted n g := by
  simp only [weighted, map_add, add_mul, sum_add_distrib]

lemma weighted_scale (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    C c * weighted n f = weighted n (fun j => c * f j) := by
  rw [weighted, mul_sum, weighted]
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  ring

def norm (W : ℕ) (z : ℝ) : ℝ := ∑ j ∈ range W, z^j

def pure (W : ℕ) : ℝ[X] := weighted W (fun _ => 1/(W:ℝ))

def tilt (W : ℕ) (z : ℝ) : ℝ[X] := weighted W (fun j => z^j/norm W z)

def residual (W : ℕ) (z p : ℝ) : ℝ[X] :=
  weighted W (fun j => z^j/norm W z - p/(W:ℝ))

lemma norm_bounds (W : ℕ) (z : ℝ) (hW : 0 < W) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < norm W z ∧ norm W z ≤ W := by
  have hp (j : ℕ) : 0 ≤ z^j := pow_nonneg hz.le j
  have hp1 (j : ℕ) : z^j ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hz.le).trans (by simpa using hz1)
  constructor
  · exact sum_pos' (fun j _ => hp j) ⟨0, mem_range.mpr hW, by simp⟩
  · calc
      norm W z ≤ ∑ _j ∈ range W, (1:ℝ) :=
        sum_le_sum (fun j _ => hp1 j)
      _ = W := by simp

lemma mass_pure (W : ℕ) (hW : 0 < W) : mass (pure W) = 1 := by
  have hw : (W:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hW)
  rw [pure, mass_weighted]
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp [hw]

lemma mass_tilt (W : ℕ) (z : ℝ) (hn : 0 < norm W z) :
    mass (tilt W z) = 1 := by
  rw [tilt, mass_weighted, ← sum_div]
  change norm W z / norm W z = 1
  exact div_self hn.ne'

lemma split_mask (W : ℕ) (z p : ℝ) :
    tilt W z = C p * pure W + residual W z p := by
  rw [pure, weighted_scale, residual, ← weighted_add, tilt]
  apply congrArg (weighted W)
  funext j
  ring

lemma residual_nn (W : ℕ) (z p : ℝ) (hW : 0 < W) (hz : 0 < z)
    (hz1 : z ≤ 1) (hp : p ≤ z^W) : Nonneg (residual W z p) := by
  have hw : 0 < (W:ℝ) := by exact_mod_cast hW
  obtain ⟨hn, hnW⟩ := norm_bounds W z hW hz hz1
  have hpw (i j : ℕ) (hij : i ≤ j) : z^j ≤ z^i := by
    have hpow (d : ℕ) : z^d ≤ 1 := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right ih hz.le).trans (by simpa using hz1)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add]
    calc
      z^i * z^d ≤ z^i * 1 := mul_le_mul_of_nonneg_left (hpow d) (pow_nonneg hz.le i)
      _ = z^i := mul_one _
  apply nn_weighted
  intro j hj
  apply sub_nonneg.mpr
  calc
    p/(W:ℝ) ≤ z^W/(W:ℝ) := div_le_div_of_nonneg_right hp hw.le
    _ ≤ z^j/(W:ℝ) := div_le_div_of_nonneg_right
      (hpw j W (Nat.le_of_lt hj)) hw.le
    _ ≤ z^j/norm W z := div_le_div_of_nonneg_left (pow_nonneg hz.le j) hn hnW

/-- Polynomial encoding of the three low-label buckets after n+2 trials. -/
def quad (n : ℕ) : ℝ[X] :=
  (C (n:ℝ)+2)*(C (n:ℝ)+1)*C (1/2)

def bad (A R : ℝ[X]) (n : ℕ) : ℝ[X] :=
  R^(n+2) + (C (n:ℝ)+2)*A*R^(n+1) + quad n * A^2 * R^n

def good (A R : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 0
  | n+1 => (A+R)*good A R n + quad n * R^n

lemma quad_nn (n : ℕ) : Nonneg (quad n) := by
  unfold quad
  have h2 : Nonneg (2 : ℝ[X]) := by
    rw [← one_add_one_eq_two]
    exact nn_add nn_one nn_one
  exact nn_mul (nn_mul (nn_add (nn_C (Nat.cast_nonneg n)) h2)
    (nn_add (nn_C (Nat.cast_nonneg n)) nn_one)) (nn_C (by norm_num))

lemma bad_nn {A R : ℝ[X]} (hA : Nonneg A) (hR : Nonneg R) (n : ℕ) :
    Nonneg (bad A R n) := by
  have h2 : Nonneg (2 : ℝ[X]) := by
    rw [← one_add_one_eq_two]
    exact nn_add nn_one nn_one
  exact nn_add (nn_add (nn_pow hR _) (nn_mul (nn_mul
    (nn_add (nn_C (Nat.cast_nonneg n)) h2) hA) (nn_pow hR _)))
    (nn_mul (nn_mul (quad_nn n) (nn_pow hA _)) (nn_pow hR _))

lemma good_nn {A R : ℝ[X]} (hA : Nonneg A) (hR : Nonneg R) (n : ℕ) :
    Nonneg (good A R n) := by
  induction n with
  | zero => exact nn_zero
  | succ n ih =>
    exact nn_add (nn_mul (nn_add hA hR) ih) (nn_mul (quad_nn n) (nn_pow hR _))

private lemma C_two : C (2:ℝ) = (2:ℝ[X]) := by
  rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]

private lemma half_two : (2 : ℝ[X]) * C (1/2 : ℝ) = 1 := by
  rw [← C_two, ← map_mul]
  norm_num

/-- Exact finite classification, without independence of the surrounding
path variables: the good part has three pure factors, the bad part is
precisely the zero-, one-, and two-pure-label sum. -/
theorem classify (A R : ℝ[X]) (n : ℕ) :
    (A+R)^(n+2) = A^3 * good A R n + bad A R n := by
  induction n with
  | zero =>
    have hq : quad 0 = 1 := by
      calc
        quad 0 = (2:ℝ[X])*C (1/2:ℝ) := by simp [quad]
        _ = 1 := half_two
    simp only [good, bad, hq, Nat.cast_zero, map_zero, zero_add, pow_zero,
      mul_zero, one_mul, mul_one, pow_one]
    ring
  | succ n ih =>
    have hq : quad (n+1) = quad n + C (n:ℝ)+2 := by
      calc
        quad (n+1) = quad n + (C (n:ℝ)+2)*(2*C (1/2:ℝ)) := by
          simp only [quad, Nat.cast_succ, map_add, map_one]
          ring
        _ = _ := by rw [half_two]; ring
    rw [show n+1+2 = (n+2)+1 by omega, pow_succ, ih]
    simp only [good, bad, Nat.cast_succ, map_add, map_one, hq, pow_succ]
    ring

lemma mass_bad (A R : ℝ[X]) (p : ℝ) (hA : mass A = p) (hR : mass R = 1-p) :
    mass (bad A R 126) =
      (1-p)^128 + 128*p*(1-p)^127 + 8128*p^2*(1-p)^126 := by
  have hm2 : mass (2:ℝ[X]) = 2 := by rw [← C_two, mass_C]
  norm_num [bad, quad, map_add, map_mul, map_pow, hA, hR, hm2]

/-- Exact rational inequalities, not a numerical probability estimate. -/
theorem bad_mass_bound (A R : ℝ[X]) (p : ℝ)
    (hp : p = 3/8 ∨ p = 9/10) (hA : mass A = p) (hR : mass R = 1-p) :
    mass (bad A R 126) ≤ 1/(10:ℝ)^20 := by
  rw [mass_bad A R p hA hR]
  rcases hp with rfl | rfl <;> norm_num

def geom (T : ℝ[X]) (W : ℕ) : ℝ[X] := ∑ j ∈ range W, T^j

lemma geom_double (T : ℝ[X]) (W : ℕ) :
    geom T (2*W) = geom T W * (1+T^W) := by
  rw [show 2*W = W+W by omega, geom, sum_range_add]
  simp only [pow_add, ← mul_sum, geom]
  ring

def dyadic (T : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => dyadic T n * (1+T^(2^n))

theorem dyadic_geom (T : ℝ[X]) (n : ℕ) :
    dyadic T n = geom T (2^n) := by
  induction n with
  | zero => simp [dyadic, geom]
  | succ n ih =>
    rw [dyadic, ih, pow_succ, mul_comm (2^n) 2, geom_double]

lemma geom_weighted (W : ℕ) (z : ℝ) :
    geom (C z * X) W = weighted W (fun j => z^j) := by
  unfold geom weighted
  apply sum_congr rfl
  intro j _
  rw [mul_pow, map_pow]

lemma geom_normalized (W : ℕ) (z : ℝ) (hn : 0 < norm W z) :
    geom (C z * X) W = C (norm W z) * tilt W z := by
  rw [geom_weighted, tilt, weighted_scale]
  apply congrArg (weighted W)
  funext j
  field_simp [hn.ne']

/-- s(i) counts actual singleton Bernoulli factors, and l(i) counts actual
double-stride factors. In #162 these are 2*j_i (less q at i=0) and m_i-j_i.
The variable T already includes the literal positive tilt. -/
def fine (T : ℝ[X]) (s l : ℕ → ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => fine T s l n * ((1+T^(2^n))^(s n) * (1+T^(2*2^n))^(l n))

theorem fine_extract (T : ℝ[X]) (s l : ℕ → ℕ) (n : ℕ)
    (hs : ∀ i < n, 131 ≤ s i) :
    fine T s l n = dyadic T n ^ 131 * fine T (fun i => s i-131) l n := by
  induction n with
  | zero => simp [fine, dyadic]
  | succ n ih =>
    have he : (1+T^(2^n))^(s n) =
        (1+T^(2^n))^131 * (1+T^(2^n))^(s n-131) := by
      rw [← pow_add, show 131+(s n-131)=s n by have := hs n (by omega); omega]
    simp only [fine, dyadic, mul_pow]
    rw [ih (fun i hi => hs i (by omega)), he]
    ring

lemma fine_nn (T : ℝ[X]) (hT : Nonneg T) (s l : ℕ → ℕ) (n : ℕ) :
    Nonneg (fine T s l n) := by
  induction n with
  | zero => exact nn_one
  | succ n ih => exact nn_mul ih (nn_mul
      (nn_pow (nn_add nn_one (nn_pow hT _)) _)
      (nn_pow (nn_add nn_one (nn_pow hT _)) _))

lemma fine_mass_nonneg (T : ℝ[X]) (hT : 0 ≤ mass T) (s l : ℕ → ℕ) (n : ℕ) :
    0 ≤ mass (fine T s l n) := by
  induction n with
  | zero => simp [fine]
  | succ n ih =>
    simp only [fine, map_mul, map_pow, map_add, map_one]
    exact mul_nonneg ih (mul_nonneg
      (pow_nonneg (add_nonneg zero_le_one (pow_nonneg hT _)) _)
      (pow_nonneg (add_nonneg zero_le_one (pow_nonneg hT _)) _))

private lemma assemble_split (F D U G B : ℝ[X]) (p : ℝ)
    (h : D^128 = (C p*U)^3*G+B) :
    F*D^131 = U^3*(F*D^3*C (p^3)*G)+D^3*(F*B) := by
  calc
    F*D^131 = F*(D^3*D^128) := by rw [← pow_add]
    _ = F*(D^3*((C p*U)^3*G+B)) := by rw [h]
    _ = _ := by rw [mul_pow, map_pow]; ring

private lemma assemble_bad (F D B : ℝ[X]) (hmD : mass D = 1)
    (hF : 0 ≤ mass F) (hb : mass B ≤ 1/(10:ℝ)^20) :
    mass (D^3*(F*B)) ≤ (1/(10:ℝ)^20)*mass (F*D^131) := by
  simp only [map_mul, map_pow, hmD, one_pow, one_mul, mul_one]
  calc
    mass F * mass B ≤ mass F * (1/(10:ℝ)^20) := mul_le_mul_of_nonneg_left hb hF
    _ = _ := mul_comm _ _

/-- On a sufficient literal path all 131 masks are available. Three
unbiased uniform masks occur in the good component and three untouched
tilted masks occur in the exceptional component. The latter's mass is at
most 10^-20 of the original fine path mass, uniformly in path and depth. -/
theorem literal_fine_classification (z p : ℝ) (s l : ℕ → ℕ) (n : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hp : p = 3/8 ∨ p = 9/10) (hpy : p ≤ z^(2^n))
    (hs : ∀ i < n, 131 ≤ s i) :
    ∃ G B : ℝ[X], Nonneg G ∧ Nonneg B ∧
      fine (C z*X) s l n =
        pure (2^n)^3 * G + tilt (2^n) z ^ 3 * B ∧
      mass (tilt (2^n) z ^ 3 * B) ≤
        (1/(10:ℝ)^20) * mass (fine (C z*X) s l n) := by
  set W := 2^n
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨hn, _⟩ := norm_bounds W z hW hz hz1
  have hp0 : 0 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  set U := pure W
  set D := tilt W z
  let A := C p * U
  let R := residual W z p
  let F := C (norm W z)^131 * fine (C z*X) (fun i => s i-131) l n
  have hU : Nonneg U := nn_weighted _ _ (fun _ _ => by positivity)
  have hD : Nonneg D := nn_weighted _ _ (fun _ _ => div_nonneg (pow_nonneg hz.le _) hn.le)
  have hA : Nonneg A := nn_mul (nn_C hp0) hU
  have hR : Nonneg R := residual_nn W z p hW hz hz1 hpy
  have hF : Nonneg F := nn_mul (nn_pow (nn_C hn.le) _)
    (fine_nn _ (nn_mul (nn_C hz.le) nn_X) _ _ _)
  have he : D = A+R := split_mask W z p
  have hmD : mass D = 1 := mass_tilt W z hn
  have hmA : mass A = p := by simp [A, U, mass_pure W hW]
  have hmR : mass R = 1-p := by
    have h := congrArg mass he
    rw [map_add, hmD, hmA] at h
    linarith
  have hmF : 0 ≤ mass F := by
    simp only [F, map_mul, map_pow, mass_C]
    apply mul_nonneg (pow_nonneg hn.le _)
    apply fine_mass_nonneg
    simp [hz.le]
  have hf : fine (C z*X) s l n = F * D^131 := by
    rw [fine_extract _ _ _ _ hs, dyadic_geom, geom_normalized W z hn]
    simp only [F, D, W, mul_pow]
    ring
  have hc : D^128 = A^3*good A R 126 + bad A R 126 := by
    rw [he]
    exact classify A R 126
  have hGnn : Nonneg (good A R 126) := good_nn hA hR _
  have hBnn : Nonneg (bad A R 126) := bad_nn hA hR _
  have hBmass : mass (bad A R 126) ≤ 1/(10:ℝ)^20 := bad_mass_bound A R p hp hmA hmR
  generalize good A R 126 = G at hc hGnn
  generalize bad A R 126 = B at hc hBnn hBmass
  refine ⟨F * D^3 * C (p^3) * G, F * B,
    nn_mul (nn_mul (nn_mul hF (nn_pow hD _)) (nn_C (pow_nonneg hp0 _))) hGnn,
    nn_mul hF hBnn, ?_, ?_⟩
  · rw [hf, show D^131 = D^3 * D^128 by rw [← pow_add], hc]
    dsimp only [A]
    rw [mul_pow, map_pow]
    ring
  · rw [hf]
    exact assemble_bad F D B hmD hmF hBmass

/-- Tilt the original (integer exponent) fine-path factor literally. -/
theorem fine_comp (T : ℝ[X]) (s l : ℕ → ℕ) (n : ℕ) :
    (fine X s l n).comp T = fine T s l n := by
  induction n with
  | zero => simp [fine]
  | succ n ih =>
    simp only [fine, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp, ih]

/-- The source path's actual exponents, not independent random counts.
The two possible root deletions q=1,2 are included. -/
theorem sufficient_source_path (z p : ℝ) (m j : ℕ → ℕ) (n q : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hp : p = 3/8 ∨ p = 9/10)
    (hpy : p ≤ z^(2^n)) (hq : q ≤ 2)
    (hs : ∀ i < n, 512 ≤ m i ∧ j i ≤ m i ∧ m i-j i ≤ m i/2) :
    ∃ G B : ℝ[X], Nonneg G ∧ Nonneg B ∧
      (fine X (fun i => 2*j i - if i=0 then q else 0)
        (fun i => m i-j i) n).comp (C z*X) =
        pure (2^n)^3 * G + tilt (2^n) z ^ 3 * B ∧
      mass (tilt (2^n) z ^ 3 * B) ≤
        (1/(10:ℝ)^20) * mass ((fine X (fun i => 2*j i - if i=0 then q else 0)
          (fun i => m i-j i) n).comp (C z*X)) := by
  have hc (i : ℕ) (hi : i < n) : 131 ≤ 2*j i - if i=0 then q else 0 := by
    obtain ⟨hm, hj, hl⟩ := hs i hi
    split_ifs <;> omega
  simpa only [fine_comp] using
    literal_fine_classification z p (fun i => 2*j i - if i=0 then q else 0)
      (fun i => m i-j i) n hz hz1 hp hpy hc


end

#print axioms sufficient_source_path
#print axioms literal_fine_classification
#print axioms bad_mass_bound

end Swarm.BBFM7.LiteralUniformClassification
