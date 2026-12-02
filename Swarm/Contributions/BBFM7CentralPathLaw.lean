import Swarm.Contributions.BBFM7StoppedDeficiency
import Swarm.Contributions.BBFM7LiteralUniformClassification
import Swarm.Contributions.BBFM7LiteralDeficiency
import Mathlib.Tactic

/-!
# Literal source polynomial path-law identification

Connects the actual binary numerator `numB (2 * m)` and positive core
`(1 + X) ^ (2 - q) * corePrefix m m` (for `q ∈ {0, 1, 2}`) directly to the
finite depth-`s` binary-splitting path tree and proves that:

1. The sum of the literal path polynomials `fine_γ(zX) * Q_{M, a(γ)}((zX)^W)`
   over all admissible depth-`s` paths equals the tilted source polynomial.
2. The normalized path weights `mass(P_γ) / mass(F)` are identical to the
   iterated conditional path law `pathExpect` and stopped deficiency cost
   `firstCost` of `BBFM7JointLagMoments` and `BBFM7StoppedDeficiency`, with no
   independence or surrogate-distribution assumptions.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential
open Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential.Stopped
open scoped BigOperators

namespace Swarm.BBFM7.CentralPathLaw

noncomputable section

/-- Real-coefficient polynomial obtained by tilting `P : ℤ[X]` at `z : ℝ`,
i.e., `P(z X) = ∑ k, (P.coeff k : ℝ) * z^k * X^k`. -/
def tiltedPoly (P : ℤ[X]) (z : ℝ) : ℝ[X] :=
  (P.map (Int.castRingHom ℝ)).comp (C z * X)

/-- Evaluation mass `P(1)` for a real polynomial. -/
def polyMass (P : ℝ[X]) : ℝ := P.eval 1

lemma tiltedPoly_zero (z : ℝ) : tiltedPoly 0 z = 0 := by
  simp [tiltedPoly]

lemma tiltedPoly_add (P Q : ℤ[X]) (z : ℝ) :
    tiltedPoly (P + Q) z = tiltedPoly P z + tiltedPoly Q z := by
  simp [tiltedPoly, Polynomial.map_add, Polynomial.add_comp]

lemma tiltedPoly_mul (P Q : ℤ[X]) (z : ℝ) :
    tiltedPoly (P * Q) z = tiltedPoly P z * tiltedPoly Q z := by
  simp [tiltedPoly, Polynomial.map_mul, Polynomial.mul_comp]

lemma tiltedPoly_pow (P : ℤ[X]) (n : ℕ) (z : ℝ) :
    tiltedPoly (P ^ n) z = (tiltedPoly P z) ^ n := by
  simp [tiltedPoly, Polynomial.map_pow, Polynomial.pow_comp]

lemma tiltedPoly_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ[X]) (z : ℝ) :
    tiltedPoly (∑ i ∈ s, f i) z = ∑ i ∈ s, tiltedPoly (f i) z := by
  induction s using Finset.induction_on with
  | empty => simp [tiltedPoly_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tiltedPoly_add, ih]

lemma tiltedPoly_one_add_X (z : ℝ) :
    tiltedPoly (1 + X) z = 1 + C z * X := by
  simp [tiltedPoly]

lemma tiltedPoly_one_add_X_sq (z : ℝ) :
    tiltedPoly (1 + X ^ 2) z = 1 + (C z * X) ^ 2 := by
  simp [tiltedPoly]

lemma tiltedPoly_comp_X_sq (P : ℤ[X]) (z : ℝ) :
    tiltedPoly (P.comp (X ^ 2)) z = (tiltedPoly P (z ^ 2)).comp (X ^ 2) := by
  simp only [tiltedPoly, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, mul_pow, ← map_pow]

lemma tiltedPoly_comp_X_pow (P : ℤ[X]) (W : ℕ) (z : ℝ) :
    tiltedPoly (P.comp (X ^ W)) z = (tiltedPoly P (z ^ W)).comp (X ^ W) := by
  simp only [tiltedPoly, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, mul_pow, ← map_pow]

lemma tiltedPoly_coeff (P : ℤ[X]) (z : ℝ) (k : ℕ) :
    (tiltedPoly P z).coeff k = (P.coeff k : ℝ) * z ^ k := by
  unfold tiltedPoly
  rw [Polynomial.comp_eq_sum_left]
  simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    mul_pow, ← C_pow, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · simp [Polynomial.coeff_map]
  · have h0 : (P.map (Int.castRingHom ℝ)).coeff k = 0 :=
      Polynomial.notMem_support_iff.mp hk
    rw [Polynomial.coeff_map] at h0
    have h0' : (P.coeff k : ℝ) = 0 := h0
    simp [h0']

lemma tiltedPoly_nonneg (P : ℤ[X]) (hP : ∀ k, 0 ≤ P.coeff k) (z : ℝ) (hz : 0 ≤ z) :
    ∀ k, 0 ≤ (tiltedPoly P z).coeff k := by
  intro k
  rw [tiltedPoly_coeff]
  exact mul_nonneg (by exact_mod_cast hP k) (pow_nonneg hz k)

lemma polyMass_tiltedPoly (P : ℤ[X]) (z : ℝ) :
    polyMass (tiltedPoly P z) = SourcePathKernel.mass z P := by
  simp [polyMass, tiltedPoly, SourcePathKernel.mass, Polynomial.eval_comp, Polynomial.eval_map]

lemma polyMass_comp_X_pow (P : ℝ[X]) (W : ℕ) :
    polyMass (P.comp (X ^ W)) = polyMass P := by
  simp [polyMass, Polynomial.eval_comp]

lemma polyMass_mul (P Q : ℝ[X]) : polyMass (P * Q) = polyMass P * polyMass Q := by
  simp [polyMass]

lemma polyMass_list_sum (l : List ℝ[X]) :
    polyMass l.sum = (l.map polyMass).sum := by
  induction l with
  | nil => simp [polyMass]
  | cons a t ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    change (a + t.sum).eval 1 = polyMass a + (t.map polyMass).sum
    rw [Polynomial.eval_add]
    exact congrArg (polyMass a + ·) ih

/-- The actual prefix polynomial family: `q = 0` is `prefixNumerator m a`,
while `q = 1, 2` are `(1 + X)^(2 - q) * corePrefix m a`. -/
def prefixFamily (m a q : ℕ) : ℤ[X] :=
  if q = 0 then prefixNumerator m a else (1 + X) ^ (2 - q) * corePrefix m a

/-- The actual full-row family: `q = 0` is `numB (2 * m)`,
`q = 1` is `(1 + X) * corePrefix m m`, and `q = 2` is `corePrefix m m`. -/
def sourceFamily (m q : ℕ) : ℤ[X] :=
  prefixFamily m m q

lemma sourceFamily_zero (m : ℕ) : sourceFamily m 0 = numB (2 * m) := by
  simp [sourceFamily, prefixFamily, prefixNumerator, tailFactor_self]

lemma prefixNumerator_nonnegative (m a : ℕ) : ∀ k, 0 ≤ (prefixNumerator m a).coeff k :=
  coeff_mul_nonneg _ _ (tailFactor_nonneg m a) (numB_nonneg (2 * a))

lemma prefixFamily_nonneg (m a q : ℕ) : ∀ k, 0 ≤ (prefixFamily m a q).coeff k := by
  intro k
  unfold prefixFamily
  split_ifs
  · exact prefixNumerator_nonnegative m a k
  · exact coeff_mul_nonneg _ _ (binomial_coeff_nonneg (2 - q)) (corePrefix_nonnegative m a) k

/-- Exact one-step expansion of `prefixFamily m a q` into depth-1 branches
indexed by excess `e ∈ range (a - b + 1)` with `j = a - e`. -/
theorem prefixFamily_step (m a q : ℕ) (ha : a ≤ m) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ a) :
    prefixFamily m a q =
      ∑ e ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
        (1 + X) ^ (2 * (a - e) - q) * (1 + X ^ 2) ^ (m - (a - e)) *
          (prefixNumerator (m / 2) ((a - e) / 2)).comp (X ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [prefixFamily, ↓reduceIte, Nat.sub_zero]
    rw [prefixNumerator_eq_blocks m a ha]
    have hrev :
        (∑ j ∈ Finset.range (a + 1), sourceBlock m j) =
          ∑ e ∈ Finset.range (a + 1), sourceBlock m (a - e) := by
      refine Finset.sum_bij (fun j _ => a - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j1 hj1 j2 hj2 heq
        have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega
      · intro e he
        refine ⟨a - e, Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega), ?_⟩
        have := Finset.mem_range.mp he; omega
      · intro j hj; have := Finset.mem_range.mp hj; congr 1; omega
    rw [hrev]
    apply Finset.sum_congr rfl
    intro e _
    exact source_block_two_level m (a - e) (by omega)
  · simp only [hq0, ↓reduceIte] at hb ⊢
    unfold prefixFamily
    simp only [hq0, ↓reduceIte]
    unfold corePrefix
    rw [Finset.mul_sum]
    have hrev :
        (∑ j ∈ Finset.range a,
            (1 + X) ^ (2 - q) *
              (tailFactor m (j + 1) * (1 + X) ^ (2 * j) * (numB (j + 1)).comp (X ^ 2))) =
          ∑ e ∈ Finset.range (a - 1 + 1),
            (1 + X) ^ (2 - q) *
              (tailFactor m (a - e) * (1 + X) ^ (2 * (a - e - 1)) *
                (numB (a - e)).comp (X ^ 2)) := by
      refine Finset.sum_bij (fun j _ => a - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j1 hj1 j2 hj2 heq
        have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega
      · intro e he
        refine ⟨a - 1 - e, Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega), ?_⟩
        have := Finset.mem_range.mp he; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        have h1 : a - (a - 1 - j) = j + 1 := by omega
        rw [h1]
        simp
    rw [hrev]
    apply Finset.sum_congr rfl
    intro e he
    have hje : 1 ≤ a - e := by have := Finset.mem_range.mp he; omega
    have hjm : a - e ≤ m := by omega
    rw [tail_split m (a - e) hjm, numB_even_part (a - e)]
    rw [show prefixNumerator (m / 2) ((a - e) / 2) =
          tailFactor (m / 2) ((a - e) / 2) * numB (2 * ((a - e) / 2)) from rfl]
    rw [Polynomial.mul_comp]
    have hexp : 2 - q + 2 * (a - e - 1) = 2 * (a - e) - q := by omega
    calc
      (1 + X) ^ (2 - q) *
          ((1 + X ^ 2) ^ (m - (a - e)) * (tailFactor (m / 2) ((a - e) / 2)).comp (X ^ 2) *
            (1 + X) ^ (2 * (a - e - 1)) * (numB (2 * ((a - e) / 2))).comp (X ^ 2))
        = (1 + X) ^ (2 - q) * (1 + X) ^ (2 * (a - e - 1)) * (1 + X ^ 2) ^ (m - (a - e)) *
            ((tailFactor (m / 2) ((a - e) / 2)).comp (X ^ 2) *
              (numB (2 * ((a - e) / 2))).comp (X ^ 2)) := by ring
      _ = (1 + X) ^ (2 * (a - e) - q) * (1 + X ^ 2) ^ (m - (a - e)) *
            ((tailFactor (m / 2) ((a - e) / 2)).comp (X ^ 2) *
              (numB (2 * ((a - e) / 2))).comp (X ^ 2)) := by rw [← pow_add, hexp]

/-- Mass of `prefixFamily m a q` at `z ≥ 0` in terms of `excessWeight`. -/
theorem mass_prefixFamily_eq_excess (m a q : ℕ) (ha : a ≤ m) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ a) (z : ℝ) :
    (1 + z) ^ q * polyMass (tiltedPoly (prefixFamily m a q) z) =
      ∑ e ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
        excessWeight m a (if q = 0 then 0 else 1) z e := by
  rw [polyMass_tiltedPoly]
  by_cases hq0 : q = 0
  · subst hq0
    simp only [prefixFamily, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
    exact (excess_total_source m a ha z).symm
  · simp only [hq0, ↓reduceIte] at hb ⊢
    unfold prefixFamily
    simp only [hq0, ↓reduceIte]
    have hm : SourcePathKernel.mass z ((1 + X) ^ (2 - q) * corePrefix m a) =
        (1 + z) ^ (2 - q) * SourcePathKernel.mass z (corePrefix m a) := by
      simp [SourcePathKernel.mass, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
    rw [hm, ← mul_assoc, ← pow_add, show q + (2 - q) = 2 by omega,
      show a - 1 + 1 = a by omega]
    exact (excess_total_core m a hb z).symm

theorem polyMass_prefixFamily_pos (m a q : ℕ) (ha : a ≤ m) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ a) (z : ℝ) (hz : 0 ≤ z) :
    0 < polyMass (tiltedPoly (prefixFamily m a q) z) := by
  have h1 := mass_prefixFamily_eq_excess m a q ha hq hb z
  have h2 := excess_total_positive m a (if q = 0 then 0 else 1) ha z hz
  have h3 : 0 < (1 + z) ^ q := by positivity
  nlinarith

/-- Finite list of all admissible depth-`s` binary-splitting paths `[j_0, ..., j_{s-1}]`,
ordered to match `excessWeight` at every level. -/
def pathList : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _, _ => [[]]
  | s + 1, m, a, b =>
    (List.range (a - b + 1)).flatMap fun e =>
      let j := a - e
      (pathList s (m / 2) (j / 2) 0).map (fun tl => j :: tl)

/-- Level-`r` chosen block index `j_r` along path `γ`. -/
def pathJ (γ : List ℕ) (r : ℕ) : ℕ := γ.getD r 0

/-- Level-`r` lag `l_r = m_r - j_r` along path `γ`. -/
def pathL (m : ℕ) (γ : List ℕ) (r : ℕ) : ℕ := levelRow r m - pathJ γ r

/-- Level-`r` singleton exponent `s_r = 2 * j_r - q * 1_{r=0}` along path `γ`. -/
def pathS (γ : List ℕ) (q r : ℕ) : ℕ := 2 * pathJ γ r - if r = 0 then q else 0

/-- Remaining coarse prefix index `a_s` after traversing `γ`. -/
def pathCoarse : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, j :: tl => pathCoarse (j / 2) tl

/-- Literal fine-path polynomial `fine (C z * X) (pathS γ q) (pathL m γ) s`. -/
def pathFinePoly (z : ℝ) (m q s : ℕ) (γ : List ℕ) : ℝ[X] :=
  LiteralUniformClassification.fine (C z * X) (pathS γ q) (pathL m γ) s

/-- Literal coarse suffix polynomial `(prefixNumerator M a_s)((zX)^W)`. -/
def pathCoarsePoly (z : ℝ) (m s a : ℕ) (γ : List ℕ) : ℝ[X] :=
  (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse a γ)) (z ^ (2 ^ s))).comp (X ^ (2 ^ s))

/-- Full tilted path polynomial `fine_γ(zX) * Q_{M, a(γ)}((zX)^W)`. -/
def pathFullPoly (z : ℝ) (m q s a : ℕ) (γ : List ℕ) : ℝ[X] :=
  pathFinePoly z m q s γ * pathCoarsePoly z m s a γ

/-- Helper: `LiteralUniformClassification.fine` equals `LiteralDeficiency.path`. -/
lemma fine_eq_deficiency_path (T : ℝ[X]) (s l : ℕ → ℕ) (n : ℕ) :
    LiteralUniformClassification.fine T s l n = LiteralDeficiency.path T s l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [LiteralUniformClassification.fine, LiteralDeficiency.path, ih]

/-- Helper: shifting the level functions of `fine` by 1 corresponds to substituting `T ↦ T^2`. -/
lemma fine_shift (T : ℝ[X]) (s l : ℕ → ℕ) (n : ℕ) :
    LiteralUniformClassification.fine T s l (n + 1) =
      (1 + T) ^ (s 0) * (1 + T ^ 2) ^ (l 0) *
        LiteralUniformClassification.fine (T ^ 2) (fun r => s (r + 1)) (fun r => l (r + 1)) n := by
  induction n with
  | zero =>
    simp [LiteralUniformClassification.fine]
  | succ n ih =>
    rw [LiteralUniformClassification.fine, ih, LiteralUniformClassification.fine]
    have h1 : T ^ 2 ^ (n + 1) = (T ^ 2) ^ 2 ^ n := by
      rw [← pow_mul, pow_succ, mul_comm]
    have h2 : T ^ (2 * 2 ^ (n + 1)) = (T ^ 2) ^ (2 * 2 ^ n) := by
      rw [← pow_mul, pow_succ]; ring_nf
    rw [h1, h2]
    ring

lemma fine_comp_X_sq (z : ℝ) (s l : ℕ → ℕ) (n : ℕ) :
    (LiteralUniformClassification.fine (C (z ^ 2) * X) s l n).comp (X ^ 2) =
      LiteralUniformClassification.fine ((C z * X) ^ 2) s l n := by
  induction n with
  | zero =>
    simp [LiteralUniformClassification.fine]
  | succ n ih =>
    simp only [LiteralUniformClassification.fine, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.add_comp, Polynomial.one_comp, Polynomial.C_comp, Polynomial.X_comp, ih]
    have hT : C (z ^ 2) * X ^ 2 = (C z * X) ^ 2 := by
      rw [mul_pow, map_pow]
    rw [hT]

lemma pathFinePoly_cons (z : ℝ) (m q s j : ℕ) (tl : List ℕ) :
    pathFinePoly z m q (s + 1) (j :: tl) =
      (1 + C z * X) ^ (2 * j - q) * (1 + (C z * X) ^ 2) ^ (m - j) *
        (pathFinePoly (z ^ 2) (m / 2) 0 s tl).comp (X ^ 2) := by
  unfold pathFinePoly
  rw [fine_shift]
  have hs0 : pathS (j :: tl) q 0 = 2 * j - q := by simp [pathS, pathJ]
  have hl0 : pathL m (j :: tl) 0 = m - j := by simp [pathL, pathJ, levelRow]
  have hs1 : (fun r => pathS (j :: tl) q (r + 1)) = pathS tl 0 := by
    funext r; simp [pathS, pathJ]
  have hl1 : (fun r => pathL m (j :: tl) (r + 1)) = pathL (m / 2) tl := by
    funext r; simp [pathL, pathJ, levelRow]
  rw [hs0, hl0, hs1, hl1, fine_comp_X_sq]

lemma pathCoarsePoly_cons (z : ℝ) (m s a j : ℕ) (tl : List ℕ) :
    pathCoarsePoly z m (s + 1) a (j :: tl) =
      (pathCoarsePoly (z ^ 2) (m / 2) s (j / 2) tl).comp (X ^ 2) := by
  unfold pathCoarsePoly
  simp only [levelRow, pathCoarse, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp]
  have h1 : (z ^ 2) ^ (2 ^ s) = z ^ (2 ^ (s + 1)) := by
    rw [← pow_mul, pow_succ, mul_comm]
  have h2 : (X ^ 2 : ℝ[X]) ^ (2 ^ s) = X ^ (2 ^ (s + 1)) := by
    rw [← pow_mul, pow_succ, mul_comm]
  rw [h1, h2]

lemma pathFullPoly_cons (z : ℝ) (m q s a j : ℕ) (tl : List ℕ) :
    pathFullPoly z m q (s + 1) a (j :: tl) =
      (1 + C z * X) ^ (2 * j - q) * (1 + (C z * X) ^ 2) ^ (m - j) *
        (pathFullPoly (z ^ 2) (m / 2) 0 s (j / 2) tl).comp (X ^ 2) := by
  unfold pathFullPoly
  rw [pathFinePoly_cons, pathCoarsePoly_cons, Polynomial.mul_comp]
  ring

private lemma list_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ e ∈ Finset.range n, f e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma list_map_sum_comp (l : List ℝ[X]) (P : ℝ[X]) :
    (l.map (fun Q => Q.comp P)).sum = l.sum.comp P := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Polynomial.add_comp, ih]

private lemma list_map_sum_mul_left (c : ℝ[X]) (l : List ℝ[X]) :
    (l.map (fun Q => c * Q)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private lemma list_sum_flatMap {α β γ : Type*} [AddCommMonoid γ]
    (l : List α) (g : α → List β) (f : β → γ) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_map_mul_sum {α : Type*} (c : ℝ) (l : List α) (f : α → ℝ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

/-- Exact polynomial identity for `q = 0` at every depth `s ≥ 0`. -/
theorem pathList_poly_sum_zero (s m a : ℕ) (ha : a ≤ m) (z : ℝ) :
    ((pathList s m a 0).map (pathFullPoly z m 0 s a)).sum =
      tiltedPoly (prefixNumerator m a) z := by
  induction s generalizing m a z with
  | zero =>
    simp [pathList, pathFullPoly, pathFinePoly, pathCoarsePoly,
      LiteralUniformClassification.fine, levelRow, pathCoarse]
  | succ s ih =>
    rw [pathList, list_sum_flatMap]
    have hstep := prefixFamily_step m a 0 ha (by omega) trivial
    simp only [prefixFamily, ↓reduceIte, Nat.sub_zero] at hstep
    rw [hstep, tiltedPoly_sum, ← list_sum_range]
    congr 1
    apply List.map_congr_left
    intro e _
    rw [List.map_map]
    have hcomp :
        (fun tl => pathFullPoly z m 0 (s + 1) a ((a - e) :: tl)) =
          fun tl =>
            (1 + C z * X) ^ (2 * (a - e)) * (1 + (C z * X) ^ 2) ^ (m - (a - e)) *
              (pathFullPoly (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl).comp (X ^ 2) := by
      funext tl
      simpa using pathFullPoly_cons z m 0 s a (a - e) tl
    change ((pathList s (m / 2) ((a - e) / 2) 0).map
      (fun tl => pathFullPoly z m 0 (s + 1) a ((a - e) :: tl))).sum = _
    rw [hcomp]
    have h1 :
        ((pathList s (m / 2) ((a - e) / 2) 0).map
          (fun tl =>
            (1 + C z * X) ^ (2 * (a - e)) * (1 + (C z * X) ^ 2) ^ (m - (a - e)) *
              (pathFullPoly (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl).comp (X ^ 2))).sum =
        (1 + C z * X) ^ (2 * (a - e)) * (1 + (C z * X) ^ 2) ^ (m - (a - e)) *
          (((pathList s (m / 2) ((a - e) / 2) 0).map
            (pathFullPoly (z ^ 2) (m / 2) 0 s ((a - e) / 2))).sum).comp (X ^ 2) := by
      rw [← list_map_sum_comp, ← list_map_sum_mul_left, List.map_map, List.map_map]
      rfl
    rw [h1, ih (m / 2) ((a - e) / 2) (by omega) (z ^ 2)]
    rw [tiltedPoly_mul, tiltedPoly_mul, tiltedPoly_pow, tiltedPoly_pow,
      tiltedPoly_one_add_X, tiltedPoly_one_add_X_sq, tiltedPoly_comp_X_sq]

/-- Exact polynomial identity for all `q ∈ {0, 1, 2}` and every depth `s ≥ 1`. -/
theorem pathList_poly_sum (s m a q : ℕ) (hs : 1 ≤ s) (ha : a ≤ m) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ a) (z : ℝ) :
    ((pathList s m a (if q = 0 then 0 else 1)).map (pathFullPoly z m q s a)).sum =
      tiltedPoly (prefixFamily m a q) z := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [pathList, list_sum_flatMap]
  rw [prefixFamily_step m a q ha hq hb, tiltedPoly_sum, ← list_sum_range]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [List.map_map]
  have hcomp :
      (fun tl => pathFullPoly z m q (s + 1) a ((a - e) :: tl)) =
        fun tl =>
          (1 + C z * X) ^ (2 * (a - e) - q) * (1 + (C z * X) ^ 2) ^ (m - (a - e)) *
            (pathFullPoly (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl).comp (X ^ 2) := by
    funext tl
    exact pathFullPoly_cons z m q s a (a - e) tl
  change ((pathList s (m / 2) ((a - e) / 2) 0).map
    (fun tl => pathFullPoly z m q (s + 1) a ((a - e) :: tl))).sum = _
  rw [hcomp]
  have h1 :
      ((pathList s (m / 2) ((a - e) / 2) 0).map
        (fun tl =>
          (1 + C z * X) ^ (2 * (a - e) - q) * (1 + (C z * X) ^ 2) ^ (m - (a - e)) *
            (pathFullPoly (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl).comp (X ^ 2))).sum =
      (1 + C z * X) ^ (2 * (a - e) - q) * (1 + (C z * X) ^ 2) ^ (m - (a - e)) *
        (((pathList s (m / 2) ((a - e) / 2) 0).map
          (pathFullPoly (z ^ 2) (m / 2) 0 s ((a - e) / 2))).sum).comp (X ^ 2) := by
    rw [← list_map_sum_comp, ← list_map_sum_mul_left, List.map_map, List.map_map]
    rfl
  rw [h1, pathList_poly_sum_zero s (m / 2) ((a - e) / 2) (by omega) (z ^ 2)]
  rw [tiltedPoly_mul, tiltedPoly_mul, tiltedPoly_pow, tiltedPoly_pow,
    tiltedPoly_one_add_X, tiltedPoly_one_add_X_sq, tiltedPoly_comp_X_sq]

/-- Normalized path weight `mass(P_γ) / mass(F)`. -/
def pathWeight (z : ℝ) (m q s a : ℕ) (γ : List ℕ) : ℝ :=
  polyMass (pathFullPoly z m q s a γ) / polyMass (tiltedPoly (prefixFamily m a q) z)

lemma pathWeight_nonneg (z : ℝ) (hz : 0 ≤ z) (m q s a : ℕ) (ha : a ≤ m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ a) (γ : List ℕ) :
    0 ≤ pathWeight z m q s a γ := by
  unfold pathWeight
  apply div_nonneg
  · unfold pathFullPoly
    rw [polyMass_mul, pathCoarsePoly, polyMass_comp_X_pow, polyMass_tiltedPoly]
    apply mul_nonneg
    · unfold pathFinePoly
      have hT : 0 ≤ LiteralUniformClassification.mass (C z * X) := by
        simp [LiteralUniformClassification.mass, hz]
      exact LiteralUniformClassification.fine_mass_nonneg (C z * X) hT _ _ s
    · exact mass_nonnegative (z ^ (2 ^ s)) (pow_nonneg hz _) _ (prefixNumerator_nonnegative _ _)
  · exact (polyMass_prefixFamily_pos m a q ha hq hb z hz).le

theorem pathWeight_sum_eq_one (s m a q : ℕ) (hs : 1 ≤ s) (ha : a ≤ m) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ a) (z : ℝ) (hz : 0 ≤ z) :
    ((pathList s m a (if q = 0 then 0 else 1)).map (pathWeight z m q s a)).sum = 1 := by
  have hpos := polyMass_prefixFamily_pos m a q ha hq hb z hz
  have hsum :
      ((pathList s m a (if q = 0 then 0 else 1)).map (pathWeight z m q s a)).sum =
        ((pathList s m a (if q = 0 then 0 else 1)).map
          (fun γ => polyMass (pathFullPoly z m q s a γ))).sum /
        polyMass (tiltedPoly (prefixFamily m a q) z) := by
    unfold pathWeight
    clear hpos
    induction (pathList s m a (if q = 0 then 0 else 1)) with
    | nil => simp
    | cons x t ih => simp [ih, add_div]
  have hmap :
      ((pathList s m a (if q = 0 then 0 else 1)).map
        (fun γ => polyMass (pathFullPoly z m q s a γ))).sum =
      polyMass ((pathList s m a (if q = 0 then 0 else 1)).map (pathFullPoly z m q s a)).sum := by
    rw [polyMass_list_sum, List.map_map]
    rfl
  rw [hsum, hmap, pathList_poly_sum s m a q hs ha hq hb z]
  exact div_self (ne_of_gt hpos)

/-- Helper: one-step factorization of `pathWeight` into the `excessWeight` transition
and the child `pathWeight` (for `q = 0` at child levels). -/
lemma pathWeight_cons (z : ℝ) (hz : 0 ≤ z) (m q s a e : ℕ) (ha : a ≤ m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ a)
    (he : e ≤ a - (if q = 0 then 0 else 1)) (tl : List ℕ) :
    pathWeight z m q (s + 1) a ((a - e) :: tl) =
      (excessWeight m a (if q = 0 then 0 else 1) z e /
        ∑ i ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
          excessWeight m a (if q = 0 then 0 else 1) z i) *
      pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl := by
  have h1z : (0 : ℝ) < (1 + z) ^ q := by positivity
  have hden := mass_prefixFamily_eq_excess m a q ha hq hb z
  have hchild_pos : 0 < polyMass (tiltedPoly (prefixNumerator (m / 2) ((a - e) / 2)) (z ^ 2)) := by
    simpa [prefixFamily] using
      polyMass_prefixFamily_pos (m / 2) ((a - e) / 2) 0 (by omega) (by omega) trivial (z ^ 2)
        (sq_nonneg z)
  have hpf_pos : 0 < polyMass (tiltedPoly (prefixFamily m a q) z) :=
    polyMass_prefixFamily_pos m a q ha hq hb z hz
  have hj2 : q ≤ 2 * (a - e) := by
    by_cases hq0 : q = 0
    · omega
    · simp only [hq0, ↓reduceIte] at hb he; omega
  have hexcess :
      excessWeight m a (if q = 0 then 0 else 1) z e =
        (1 + z) ^ q *
          ((1 + z) ^ (2 * (a - e) - q) * (1 + z ^ 2) ^ (m - (a - e)) *
            polyMass (tiltedPoly (prefixNumerator (m / 2) ((a - e) / 2)) (z ^ 2))) := by
    unfold excessWeight
    rw [ite_eq_left he, mass_block m (a - e) (by omega), polyMass_tiltedPoly]
    have hpow : (1 + z) ^ q * (1 + z) ^ (2 * (a - e) - q) = (1 + z) ^ (2 * (a - e)) := by
      rw [← pow_add, show q + (2 * (a - e) - q) = 2 * (a - e) by omega]
    calc
      (1 + z) ^ (2 * (a - e)) * (1 + z ^ 2) ^ (m - (a - e)) *
          SourcePathKernel.mass (z ^ 2) (prefixNumerator (m / 2) ((a - e) / 2))
        = ((1 + z) ^ q * (1 + z) ^ (2 * (a - e) - q)) * (1 + z ^ 2) ^ (m - (a - e)) *
            SourcePathKernel.mass (z ^ 2) (prefixNumerator (m / 2) ((a - e) / 2)) := by
          rw [hpow]
      _ = _ := by ring
  unfold pathWeight
  rw [pathFullPoly_cons]
  have hpf0 : prefixFamily (m / 2) ((a - e) / 2) 0 = prefixNumerator (m / 2) ((a - e) / 2) := by
    simp [prefixFamily]
  rw [hpf0]
  have hnum :
      polyMass ((1 + C z * X) ^ (2 * (a - e) - q) * (1 + (C z * X) ^ 2) ^ (m - (a - e)) *
        (pathFullPoly (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl).comp (X ^ 2)) =
      (1 + z) ^ (2 * (a - e) - q) * (1 + z ^ 2) ^ (m - (a - e)) *
        polyMass (pathFullPoly (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl) := by
    simp [polyMass, Polynomial.eval_comp]
  rw [hnum, hexcess, ← hden]
  field_simp [ne_of_gt h1z, ne_of_gt hpf_pos, ne_of_gt hchild_pos]

private lemma pathWeight_sum_zero_all (s m a : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    ((pathList s m a 0).map (pathWeight z m 0 s a)).sum = 1 := by
  cases s with
  | zero =>
    simp only [pathList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold pathWeight
    have hpos : 0 < polyMass (tiltedPoly (prefixFamily m a 0) z) :=
      polyMass_prefixFamily_pos m a 0 ha (by omega) trivial z hz
    have heq : pathFullPoly z m 0 0 a [] = tiltedPoly (prefixFamily m a 0) z := by
      simp [pathFullPoly, pathFinePoly, pathCoarsePoly, LiteralUniformClassification.fine,
        levelRow, pathCoarse, prefixFamily]
    rw [heq, div_self (ne_of_gt hpos)]
  | succ s' =>
    simpa using pathWeight_sum_eq_one (s' + 1) m a 0 (by omega) ha (by omega) trivial z hz

/-- Exact marginal law identity for `q = 0`: the literal path-weight expectation
of any function `f` of `pathL m γ i` equals `pathExpect i m a 0 z f`. -/
theorem pathList_expect_eq_pathExpect_zero (s i m a : ℕ) (hi : i < s) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (f : ℕ → ℝ) :
    ((pathList s m a 0).map (fun γ => pathWeight z m 0 s a γ * f (pathL m γ i))).sum =
      pathExpect i m a 0 z f := by
  induction s generalizing i m a z with
  | zero => omega
  | succ s ih =>
    rw [pathList, list_sum_flatMap]
    cases i with
    | zero =>
      have hcond :
          pathExpect 0 m a 0 z f =
            ∑ e ∈ Finset.range (a + 1),
              (excessWeight m a 0 z e / ∑ j ∈ Finset.range (a + 1), excessWeight m a 0 z j) *
                f (m - a + e) := by
        simp only [pathExpect, conditional, weighted, Nat.sub_zero, mul_one, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro e _
        ring
      rw [hcond, ← list_sum_range]
      congr 1
      apply List.map_congr_left
      intro e he
      have he' : e ≤ a := by have := List.mem_range.mp he; omega
      rw [List.map_map]
      have hrew :
          (fun tl => pathWeight z m 0 (s + 1) a ((a - e) :: tl) *
            f (pathL m ((a - e) :: tl) 0)) =
          fun tl =>
            ((excessWeight m a 0 z e / ∑ j ∈ Finset.range (a + 1), excessWeight m a 0 z j) *
              f (m - a + e)) *
            pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl := by
        funext tl
        have hwc := pathWeight_cons z hz m 0 s a e ha (by omega) trivial (by simpa using he') tl
        simp only [↓reduceIte, Nat.sub_zero] at hwc
        rw [hwc]
        have hl : pathL m ((a - e) :: tl) 0 = m - a + e := by
          simp [pathL, pathJ, levelRow]; omega
        rw [hl]; ring
      change ((pathList s (m / 2) ((a - e) / 2) 0).map
        (fun tl => pathWeight z m 0 (s + 1) a ((a - e) :: tl) *
          f (pathL m ((a - e) :: tl) 0))).sum = _
      rw [hrew, list_map_mul_sum,
        pathWeight_sum_zero_all s (m / 2) ((a - e) / 2) (by omega) (z ^ 2) (sq_nonneg z),
        mul_one]
    | succ i =>
      have hcond :
          pathExpect (i + 1) m a 0 z f =
            ∑ e ∈ Finset.range (a + 1),
              (excessWeight m a 0 z e / ∑ j ∈ Finset.range (a + 1), excessWeight m a 0 z j) *
                pathExpect i (m / 2) ((a - e) / 2) 0 (z ^ 2) f := by
        simp only [pathExpect, conditional, weighted, Nat.sub_zero, mul_one, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro e he
        have he' : e ≤ a := by have := Finset.mem_range.mp he; omega
        have hm_sub : m - (m - a + e) = a - e := by omega
        rw [hm_sub]; ring
      rw [hcond, ← list_sum_range]
      congr 1
      apply List.map_congr_left
      intro e he
      have he' : e ≤ a := by have := List.mem_range.mp he; omega
      rw [List.map_map]
      have hrew :
          (fun tl => pathWeight z m 0 (s + 1) a ((a - e) :: tl) *
            f (pathL m ((a - e) :: tl) (i + 1))) =
          fun tl =>
            (excessWeight m a 0 z e / ∑ j ∈ Finset.range (a + 1), excessWeight m a 0 z j) *
              (pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl * f (pathL (m / 2) tl i)) := by
        funext tl
        have hwc := pathWeight_cons z hz m 0 s a e ha (by omega) trivial (by simpa using he') tl
        simp only [↓reduceIte, Nat.sub_zero] at hwc
        rw [hwc]
        have hl : pathL m ((a - e) :: tl) (i + 1) = pathL (m / 2) tl i := by
          simp [pathL, pathJ, levelRow]
        rw [hl]; ring
      change ((pathList s (m / 2) ((a - e) / 2) 0).map
        (fun tl => pathWeight z m 0 (s + 1) a ((a - e) :: tl) *
          f (pathL m ((a - e) :: tl) (i + 1)))).sum = _
      rw [hrew, list_map_mul_sum]
      congr 1
      exact ih i (m / 2) ((a - e) / 2) (by omega) (by omega) (z ^ 2) (sq_nonneg z)

/-- Exact marginal law identity for all `q ∈ {0, 1, 2}` and `i < s`. -/
theorem pathList_expect_eq_pathExpect (s i m a q : ℕ) (hi : i < s) (ha : a ≤ m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ a) (z : ℝ) (hz : 0 ≤ z) (f : ℕ → ℝ) :
    ((pathList s m a (if q = 0 then 0 else 1)).map
      (fun γ => pathWeight z m q s a γ * f (pathL m γ i))).sum =
      pathExpect i m a (if q = 0 then 0 else 1) z f := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [pathList, list_sum_flatMap]
  cases i with
  | zero =>
    have hcond :
        pathExpect 0 m a (if q = 0 then 0 else 1) z f =
          ∑ e ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
            (excessWeight m a (if q = 0 then 0 else 1) z e /
              ∑ j ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
                excessWeight m a (if q = 0 then 0 else 1) z j) *
              f (m - a + e) := by
      simp only [pathExpect, conditional, weighted, mul_one, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [hcond, ← list_sum_range]
    congr 1
    apply List.map_congr_left
    intro e he
    have he' : e ≤ a - (if q = 0 then 0 else 1) := by have := List.mem_range.mp he; omega
    rw [List.map_map]
    have hrew :
        (fun tl => pathWeight z m q (s + 1) a ((a - e) :: tl) *
          f (pathL m ((a - e) :: tl) 0)) =
        fun tl =>
          ((excessWeight m a (if q = 0 then 0 else 1) z e /
            ∑ j ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
              excessWeight m a (if q = 0 then 0 else 1) z j) *
            f (m - a + e)) *
          pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl := by
      funext tl
      rw [pathWeight_cons z hz m q s a e ha hq hb he' tl]
      have hl : pathL m ((a - e) :: tl) 0 = m - a + e := by
        simp [pathL, pathJ, levelRow]; omega
      rw [hl]; ring
    change ((pathList s (m / 2) ((a - e) / 2) 0).map
      (fun tl => pathWeight z m q (s + 1) a ((a - e) :: tl) *
        f (pathL m ((a - e) :: tl) 0))).sum = _
    rw [hrew, list_map_mul_sum,
      pathWeight_sum_zero_all s (m / 2) ((a - e) / 2) (by omega) (z ^ 2) (sq_nonneg z),
      mul_one]
  | succ i =>
    have hcond :
        pathExpect (i + 1) m a (if q = 0 then 0 else 1) z f =
          ∑ e ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
            (excessWeight m a (if q = 0 then 0 else 1) z e /
              ∑ j ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
                excessWeight m a (if q = 0 then 0 else 1) z j) *
              pathExpect i (m / 2) ((a - e) / 2) 0 (z ^ 2) f := by
      simp only [pathExpect, conditional, weighted, mul_one, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e he
      have he' : e ≤ a := by have := Finset.mem_range.mp he; omega
      have hm_sub : m - (m - a + e) = a - e := by omega
      rw [hm_sub]; ring
    rw [hcond, ← list_sum_range]
    congr 1
    apply List.map_congr_left
    intro e he
    have he' : e ≤ a - (if q = 0 then 0 else 1) := by have := List.mem_range.mp he; omega
    rw [List.map_map]
    have hrew :
        (fun tl => pathWeight z m q (s + 1) a ((a - e) :: tl) *
          f (pathL m ((a - e) :: tl) (i + 1))) =
        fun tl =>
          (excessWeight m a (if q = 0 then 0 else 1) z e /
            ∑ j ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
              excessWeight m a (if q = 0 then 0 else 1) z j) *
            (pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl * f (pathL (m / 2) tl i)) := by
      funext tl
      rw [pathWeight_cons z hz m q s a e ha hq hb he' tl]
      have hl : pathL m ((a - e) :: tl) (i + 1) = pathL (m / 2) tl i := by
        simp [pathL, pathJ, levelRow]
      rw [hl]; ring
    change ((pathList s (m / 2) ((a - e) / 2) 0).map
      (fun tl => pathWeight z m q (s + 1) a ((a - e) :: tl) *
        f (pathL m ((a - e) :: tl) (i + 1)))).sum = _
    rw [hrew, list_map_mul_sum]
    congr 1
    exact pathList_expect_eq_pathExpect_zero s i (m / 2) ((a - e) / 2) (by omega) (by omega)
      (z ^ 2) (sq_nonneg z) f

/-- First-deficiency stopping cost along a literal path `γ` of depth `s`:
`0` if `γ` is sufficient (`∀ r < s, l_r ≤ m_r / 2`), and `(8 : ℝ)^(s - τ)` if
`τ < s` is the first level with `m_τ / 2 < l_τ`. -/
def pathStopCost : ℕ → ℕ → List ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | s + 1, m, j :: tl =>
    if m / 2 < m - j then (8 : ℝ) ^ (s + 1)
    else pathStopCost s (m / 2) tl

/-- First deficient level `τ(γ)` (returns `s` if the path is sufficient). -/
def firstDefIndex : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | s + 1, m, j :: tl =>
    if m / 2 < m - j then 0
    else firstDefIndex s (m / 2) tl + 1

lemma firstDefIndex_le (s m : ℕ) (γ : List ℕ) : firstDefIndex s m γ ≤ s := by
  induction s generalizing m γ with
  | zero => simp [firstDefIndex]
  | succ s ih =>
    cases γ with
    | nil => simp [firstDefIndex]
    | cons j tl =>
      unfold firstDefIndex
      split_ifs
      · omega
      · have := ih (m / 2) tl; omega

lemma firstDefIndex_prefix_sufficient (s m : ℕ) (γ : List ℕ) (r : ℕ)
    (hr : r < firstDefIndex s m γ) :
    pathL m γ r ≤ levelRow r m / 2 := by
  induction s generalizing m γ r with
  | zero => simp [firstDefIndex] at hr
  | succ s ih =>
    cases γ with
    | nil => simp [firstDefIndex] at hr
    | cons j tl =>
      unfold firstDefIndex at hr
      split_ifs at hr with hdef
      · omega
      · cases r with
        | zero =>
          simp only [pathL, pathJ, levelRow, List.getD_cons_zero]
          omega
        | succ r =>
          simpa [pathL, pathJ, levelRow] using ih (m / 2) tl r (by omega)

lemma pathStopCost_eq_of_lt (s m : ℕ) (γ : List ℕ) (hlen : γ.length = s) :
    pathStopCost s m γ =
      if firstDefIndex s m γ < s then (8 : ℝ) ^ (s - firstDefIndex s m γ) else 0 := by
  induction s generalizing m γ with
  | zero => simp [pathStopCost, firstDefIndex]
  | succ s ih =>
    cases γ with
    | nil => simp at hlen
    | cons j tl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold pathStopCost firstDefIndex
      split_ifs with hdef h1 h2
      · simp
      · omega
      · rw [ih (m / 2) tl hlen]
        have hlt : firstDefIndex s (m / 2) tl < s := by omega
        rw [ite_eq_left hlt]
        congr 1; omega
      · rw [ih (m / 2) tl hlen]
        have hge : ¬ firstDefIndex s (m / 2) tl < s := by omega
        rw [ite_eq_right hge]

lemma pathStopCost_nonneg (s m : ℕ) (γ : List ℕ) : 0 ≤ pathStopCost s m γ := by
  induction s generalizing m γ with
  | zero => simp [pathStopCost]
  | succ s ih =>
    cases γ with
    | nil => simp [pathStopCost]
    | cons j tl =>
      unfold pathStopCost
      split_ifs
      · positivity
      · exact ih (m / 2) tl

/-- Exact stopped-cost identity for `q = 0`. -/
theorem pathList_stopCost_eq_firstCost_zero (s m a : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    ((pathList s m a 0).map (fun γ => pathWeight z m 0 s a γ * pathStopCost s m γ)).sum =
      firstCost s m a 0 z := by
  induction s generalizing m a z with
  | zero => simp [pathList, pathStopCost, firstCost]
  | succ s ih =>
    rw [pathList, list_sum_flatMap]
    have hcond :
        firstCost (s + 1) m a 0 z =
          ∑ e ∈ Finset.range (a + 1),
            (excessWeight m a 0 z e / ∑ j ∈ Finset.range (a + 1), excessWeight m a 0 z j) *
              (if m / 2 < m - (a - e) then (8 : ℝ) ^ (s + 1)
               else firstCost s (m / 2) ((a - e) / 2) 0 (z ^ 2)) := by
      simp only [firstCost, conditional, weighted, Nat.sub_zero, mul_one, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e he
      have he' : e ≤ a := by have := Finset.mem_range.mp he; omega
      have h1 : m - a + e = m - (a - e) := by omega
      have h2 : m - (m - (a - e)) = a - e := by omega
      rw [h1, h2]; ring
    rw [hcond, ← list_sum_range]
    congr 1
    apply List.map_congr_left
    intro e he
    have he' : e ≤ a := by have := List.mem_range.mp he; omega
    rw [List.map_map]
    change ((pathList s (m / 2) ((a - e) / 2) 0).map
      (fun tl => pathWeight z m 0 (s + 1) a ((a - e) :: tl) *
        pathStopCost (s + 1) m ((a - e) :: tl))).sum = _
    by_cases hdef : m / 2 < m - (a - e)
    · rw [ite_eq_left hdef]
      have hrew :
          (fun tl => pathWeight z m 0 (s + 1) a ((a - e) :: tl) *
            pathStopCost (s + 1) m ((a - e) :: tl)) =
          fun tl =>
            ((excessWeight m a 0 z e / ∑ j ∈ Finset.range (a + 1), excessWeight m a 0 z j) *
              (8 : ℝ) ^ (s + 1)) *
            pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl := by
        funext tl
        have hwc := pathWeight_cons z hz m 0 s a e ha (by omega) trivial (by simpa using he') tl
        simp only [↓reduceIte, Nat.sub_zero] at hwc
        rw [hwc]
        simp only [pathStopCost, hdef, ↓reduceIte]
        ring
      rw [hrew, list_map_mul_sum,
        pathWeight_sum_zero_all s (m / 2) ((a - e) / 2) (by omega) (z ^ 2) (sq_nonneg z),
        mul_one]
    · rw [ite_eq_right hdef]
      have hrew :
          (fun tl => pathWeight z m 0 (s + 1) a ((a - e) :: tl) *
            pathStopCost (s + 1) m ((a - e) :: tl)) =
          fun tl =>
            (excessWeight m a 0 z e / ∑ j ∈ Finset.range (a + 1), excessWeight m a 0 z j) *
              (pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl * pathStopCost s (m / 2) tl) := by
        funext tl
        have hwc := pathWeight_cons z hz m 0 s a e ha (by omega) trivial (by simpa using he') tl
        simp only [↓reduceIte, Nat.sub_zero] at hwc
        rw [hwc]
        simp only [pathStopCost, hdef, ↓reduceIte]
        ring
      rw [hrew, list_map_mul_sum]
      congr 1
      exact ih (m / 2) ((a - e) / 2) (by omega) (z ^ 2) (sq_nonneg z)

/-- Exact stopped-cost identity for all `q ∈ {0, 1, 2}` and `1 ≤ s`. -/
theorem pathList_stopCost_eq_firstCost (s m a q : ℕ) (hs : 1 ≤ s) (ha : a ≤ m) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ a) (z : ℝ) (hz : 0 ≤ z) :
    ((pathList s m a (if q = 0 then 0 else 1)).map
      (fun γ => pathWeight z m q s a γ * pathStopCost s m γ)).sum =
      firstCost s m a (if q = 0 then 0 else 1) z := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [pathList, list_sum_flatMap]
  have hcond :
      firstCost (s + 1) m a (if q = 0 then 0 else 1) z =
        ∑ e ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
          (excessWeight m a (if q = 0 then 0 else 1) z e /
            ∑ j ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
              excessWeight m a (if q = 0 then 0 else 1) z j) *
            (if m / 2 < m - (a - e) then (8 : ℝ) ^ (s + 1)
             else firstCost s (m / 2) ((a - e) / 2) 0 (z ^ 2)) := by
    simp only [firstCost, conditional, weighted, mul_one, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    have he' : e ≤ a := by have := Finset.mem_range.mp he; omega
    have h1 : m - a + e = m - (a - e) := by omega
    have h2 : m - (m - (a - e)) = a - e := by omega
    rw [h1, h2]; ring
  rw [hcond, ← list_sum_range]
  congr 1
  apply List.map_congr_left
  intro e he
  have he' : e ≤ a - (if q = 0 then 0 else 1) := by have := List.mem_range.mp he; omega
  rw [List.map_map]
  change ((pathList s (m / 2) ((a - e) / 2) 0).map
    (fun tl => pathWeight z m q (s + 1) a ((a - e) :: tl) *
      pathStopCost (s + 1) m ((a - e) :: tl))).sum = _
  by_cases hdef : m / 2 < m - (a - e)
  · rw [ite_eq_left hdef]
    have hrew :
        (fun tl => pathWeight z m q (s + 1) a ((a - e) :: tl) *
          pathStopCost (s + 1) m ((a - e) :: tl)) =
        fun tl =>
          ((excessWeight m a (if q = 0 then 0 else 1) z e /
            ∑ j ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
              excessWeight m a (if q = 0 then 0 else 1) z j) *
            (8 : ℝ) ^ (s + 1)) *
          pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl := by
      funext tl
      rw [pathWeight_cons z hz m q s a e ha hq hb he' tl]
      simp only [pathStopCost, hdef, ↓reduceIte]
      ring
    rw [hrew, list_map_mul_sum,
      pathWeight_sum_zero_all s (m / 2) ((a - e) / 2) (by omega) (z ^ 2) (sq_nonneg z),
      mul_one]
  · rw [ite_eq_right hdef]
    have hrew :
        (fun tl => pathWeight z m q (s + 1) a ((a - e) :: tl) *
          pathStopCost (s + 1) m ((a - e) :: tl)) =
        fun tl =>
          (excessWeight m a (if q = 0 then 0 else 1) z e /
            ∑ j ∈ Finset.range (a - (if q = 0 then 0 else 1) + 1),
              excessWeight m a (if q = 0 then 0 else 1) z j) *
            (pathWeight (z ^ 2) (m / 2) 0 s ((a - e) / 2) tl * pathStopCost s (m / 2) tl) := by
      funext tl
      rw [pathWeight_cons z hz m q s a e ha hq hb he' tl]
      simp only [pathStopCost, hdef, ↓reduceIte]
      ring
    rw [hrew, list_map_mul_sum]
    congr 1
    exact pathList_stopCost_eq_firstCost_zero s (m / 2) ((a - e) / 2) (by omega) (z ^ 2)
      (sq_nonneg z)

/-- Structural invariants for every path `γ ∈ pathList s m a b`. -/
theorem mem_pathList_admissible (s m a b : ℕ) (hba : b ≤ a) (ha : a ≤ m)
    {γ : List ℕ} (hγ : γ ∈ pathList s m a b) :
    γ.length = s ∧
    (∀ r < s, pathJ γ r ≤ levelRow r m) ∧
    (1 ≤ s → b ≤ pathJ γ 0) ∧
    pathCoarse a γ ≤ levelRow s m ∧
    (1 ≤ s → pathCoarse a γ = pathJ γ (s - 1) / 2) := by
  induction s generalizing m a b γ with
  | zero =>
    simp only [pathList, List.mem_singleton] at hγ
    subst hγ
    refine ⟨rfl, fun _ h => by omega, fun h => by omega, ?_, fun h => by omega⟩
    simpa [pathCoarse, levelRow] using ha
  | succ s ih =>
    simp only [pathList, List.mem_flatMap, List.mem_range, List.mem_map] at hγ
    obtain ⟨e, he, tl, htl, rfl⟩ := hγ
    have hje : b ≤ a - e := by omega
    have hjm : a - e ≤ m := by omega
    obtain ⟨hlen, hjle, _, hcoarse, hlast⟩ := ih (m / 2) ((a - e) / 2) 0 (Nat.zero_le _) (by omega) htl
    refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
    · intro r hr
      cases r with
      | zero => simpa [pathJ, levelRow] using hjm
      | succ r => simpa [pathJ, levelRow] using hjle r (by omega)
    · intro _
      simpa [pathJ] using hje
    · simpa [pathCoarse, levelRow] using hcoarse
    · intro _
      cases s with
      | zero =>
        have hnil : tl = [] := List.eq_nil_of_length_eq_zero hlen
        subst hnil
        simp [pathCoarse, pathJ]
      | succ s' =>
        simpa [pathCoarse, pathJ] using hlast (by omega)

lemma levelRow_eq_div (r m : ℕ) : levelRow r m = m / 2 ^ r := by
  induction r generalizing m with
  | zero => simp [levelRow]
  | succ r ih =>
    rw [levelRow, ih, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- Coarse cutoff failure `a_s < M - 32` implies last-level lag `l_{s-1} ≥ 65`. -/
lemma cutoff_fail_implies_last_lag (s m a b : ℕ) (hs : 1 ≤ s) (hba : b ≤ a) (ha : a ≤ m)
    {γ : List ℕ} (hγ : γ ∈ pathList s m a b)
    (hcut : pathCoarse a γ < levelRow s m - 32) :
    65 ≤ pathL m γ (s - 1) := by
  obtain ⟨_, _, _, _, hlast⟩ := mem_pathList_admissible s m a b hba ha hγ
  have hco := hlast hs
  have hm : levelRow s m = levelRow (s - 1) m / 2 := by
    rw [levelRow_eq_div, levelRow_eq_div, Nat.div_div_eq_div_mul]
    congr 1
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  unfold pathL
  omega

/-- Every level `r < s` has `512 ≤ levelRow r m` when `256 ≤ levelRow s m`. -/
lemma levelRow_ge_512 (s m r : ℕ) (hM : 256 ≤ levelRow s m) (hr : r < s) :
    512 ≤ levelRow r m := by
  rw [levelRow_eq_div] at hM ⊢
  have h1 : 2 ^ s = 2 ^ r * 2 ^ (s - r) := by
    rw [← pow_add, show r + (s - r) = s by omega]
  have h2 : 2 ≤ 2 ^ (s - r) := by
    have : 1 ≤ s - r := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (s - r) := Nat.pow_le_pow_right (by norm_num) this
  have h3 : 2 ^ s * 256 ≤ m := by
    have := Nat.div_mul_le_self m (2 ^ s)
    nlinarith
  have h4 : 2 ^ r * 512 ≤ m := by nlinarith
  exact (Nat.le_div_iff_mul_le (by positivity)).2 (by linarith)

/-- Exact correspondence between coarse cutoff offset `M - a_s` and last-level lag `l_{s-1}`. -/
lemma coarse_loss_le_half_last_lag (s m a b : ℕ) (hs : 1 ≤ s) (hba : b ≤ a) (ha : a ≤ m)
    {γ : List ℕ} (hγ : γ ∈ pathList s m a b) :
    ((levelRow s m - pathCoarse a γ : ℕ) : ℝ) ≤ (pathL m γ (s - 1) : ℝ) / 2 + 1 / 2 := by
  obtain ⟨_, _, _, _, hlast⟩ := mem_pathList_admissible s m a b hba ha hγ
  have hco := hlast hs
  have hm : levelRow s m = levelRow (s - 1) m / 2 := by
    rw [levelRow_eq_div, levelRow_eq_div, Nat.div_div_eq_div_mul]
    congr 1
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  have hnat : 2 * (levelRow s m - pathCoarse a γ) ≤ pathL m γ (s - 1) + 1 := by
    unfold pathL; omega
  have hcast : (2 : ℝ) * ((levelRow s m - pathCoarse a γ : ℕ) : ℝ) ≤
      (pathL m γ (s - 1) : ℝ) + 1 := by exact_mod_cast hnat
  linarith

end

#print axioms pathList_poly_sum
#print axioms pathWeight_sum_eq_one
#print axioms pathList_expect_eq_pathExpect
#print axioms pathList_stopCost_eq_firstCost
#print axioms cutoff_fail_implies_last_lag

end Swarm.BBFM7.CentralPathLaw
