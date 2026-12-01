import BBFM.Binary.Results
import Mathlib.Tactic

/-!
A finite completion of a geometric law that preserves both raw moments
exactly, at *every* truncation. The terminal atom splits into two atoms,
both at or above the cutoff. Counts remain capped but scores may be real.
This makes comparison with a finite source completion entirely algebraic:
no infinite sum, derivative, tail approximation, or limit is needed.
-/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.FiniteGeometricCompletion

noncomputable section

def prob (p : ℝ) : ℝ := p/(1+p)
def jump (p : ℝ) : ℝ := (1+p)/(1-p)
def mu (p : ℝ) : ℝ := p/(1-p)
def variance (p : ℝ) : ℝ := p/(1-p)^2

lemma prob_nonneg (p : ℝ) (hp : 0 ≤ p) : 0 ≤ prob p := by
  unfold prob
  positivity

lemma prob_le_one (p : ℝ) (hp : 0 ≤ p) : prob p ≤ 1 := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+p by linarith)).2
  linarith

lemma jump_nonneg (p : ℝ) (hp : 0 ≤ p) (ht : p < 1) :
    0 ≤ jump p := by
  unfold jump
  exact div_nonneg (by linarith) (by linarith)

/-- At depth zero the count is zero in both tail atoms. The score increment
has mean b*p/(1-p) and variance b^2*p/(1-p)^2. At each additional ordinary
geometric step, either stop or advance both count and score by one unit. -/
def one (p b : ℝ) : ℕ → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | 0, F, c, x =>
    (1-prob p)*F c x+prob p*F c (x+b*jump p)
  | n+1, F, c, x =>
    (1-p)*F c x+p*one p b n F (c+1) (x+b)

def oneCount (p : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, g, c => g c
  | n+1, g, c => (1-p)*g c+p*oneCount p n g (c+1)

def oneScore (p b : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => (1-prob p)*f x+prob p*f (x+b*jump p)
  | n+1, f, x => (1-p)*f x+p*oneScore p b n f (x+b)

/-- Strictly finite expectation, linear in its integrand. -/
theorem one_smul (p b k : ℝ) (n : ℕ) (F : ℕ → ℝ → ℝ)
    (c : ℕ) (x : ℝ) :
    one p b n (fun i y => k*F i y) c x = k*one p b n F c x := by
  induction n generalizing c x with
  | zero => simp only [one]; ring
  | succ n ih => simp only [one, ih]; ring

theorem one_mono (p b : ℝ) (hp : 0 ≤ p) (ht : p < 1)
    (n : ℕ) (F H : ℕ → ℝ → ℝ) (h : ∀ i y, F i y ≤ H i y)
    (c : ℕ) (x : ℝ) :
    one p b n F c x ≤ one p b n H c x := by
  induction n generalizing c x with
  | zero =>
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h c x) (sub_nonneg.mpr (prob_le_one p hp)))
      (mul_le_mul_of_nonneg_left (h c (x+b*jump p)) (prob_nonneg p hp))
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h c x) (by linarith))
      (mul_le_mul_of_nonneg_left (ih (c+1) (x+b)) hp)

theorem one_count (p b : ℝ) (n : ℕ) (g : ℕ → ℝ) (c : ℕ) (x : ℝ) :
    one p b n (fun i _ => g i) c x = oneCount p n g c := by
  induction n generalizing c x with
  | zero => simp only [one, oneCount]; ring
  | succ n ih => simp only [one, oneCount, ih]

theorem one_score (p b : ℝ) (n : ℕ) (f : ℝ → ℝ) (c : ℕ) (x : ℝ) :
    one p b n (fun _ y => f y) c x = oneScore p b n f x := by
  induction n generalizing c x with
  | zero => rfl
  | succ n ih => simp only [one, oneScore, ih]

theorem count_antitone (p : ℝ) (hp : 0 ≤ p) (ht : p < 1)
    (n : ℕ) (g : ℕ → ℝ) (hg : Antitone g) :
    Antitone (oneCount p n g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    intro c d hcd
    exact add_le_add (mul_le_mul_of_nonneg_left (hg hcd) (by linarith))
      (mul_le_mul_of_nonneg_left (ih (by omega : c+1 ≤ d+1)) hp)

theorem score_monotone (p b : ℝ) (hp : 0 ≤ p) (ht : p < 1)
    (n : ℕ) (f : ℝ → ℝ) (hf : Monotone f) :
    Monotone (oneScore p b n f) := by
  induction n with
  | zero =>
    intro x y hxy
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hf hxy) (sub_nonneg.mpr (prob_le_one p hp)))
      (mul_le_mul_of_nonneg_left (hf (add_le_add_left hxy _)) (prob_nonneg p hp))
  | succ n ih =>
    intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf hxy) (by linarith))
      (mul_le_mul_of_nonneg_left (ih (add_le_add_left hxy _)) hp)

theorem count_le_base (p : ℝ) (hp : 0 ≤ p) (_ht : p < 1)
    (n : ℕ) (g : ℕ → ℝ) (hg : Antitone g) (c : ℕ) :
    oneCount p n g c ≤ g c := by
  induction n generalizing c with
  | zero => exact le_rfl
  | succ n ih =>
    have h := (ih (c+1)).trans (hg (Nat.le_succ c))
    calc
      oneCount p (n+1) g c ≤ (1-p)*g c+p*g c :=
        add_le_add_right (mul_le_mul_of_nonneg_left h hp) ((1-p)*g c)
      _ = g c := by ring

theorem score_ge_base (p b : ℝ) (hp : 0 ≤ p) (ht : p < 1)
    (hb : 0 ≤ b) (n : ℕ) (f : ℝ → ℝ) (hf : Monotone f) (x : ℝ) :
    f x ≤ oneScore p b n f x := by
  induction n generalizing x with
  | zero =>
    have hx : x ≤ x+b*jump p := le_add_of_nonneg_right
      (mul_nonneg hb (jump_nonneg p hp ht))
    calc
      f x = (1-prob p)*f x+prob p*f x := by ring
      _ ≤ oneScore p b 0 f x :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hf hx) (prob_nonneg p hp)) ((1-prob p)*f x)
  | succ n ih =>
    have h := (hf (le_add_of_nonneg_right hb)).trans (ih (x+b))
    calc
      f x = (1-p)*f x+p*f x := by ring
      _ ≤ oneScore p b (n+1) f x :=
        add_le_add_right (mul_le_mul_of_nonneg_left h hp) ((1-p)*f x)

lemma two_point (p a b c d : ℝ) (hp : 0 ≤ p) (ht : p < 1)
    (hg : c ≤ a) (hf : b ≤ d) :
    (1-p)*(a*b)+p*(c*d) ≤ ((1-p)*a+p*c)*((1-p)*b+p*d) := by
  apply sub_nonneg.mp
  have he : ((1-p)*a+p*c)*((1-p)*b+p*d) -
      ((1-p)*(a*b)+p*(c*d)) = p*(1-p)*((a-c)*(d-b)) := by ring
  rw [he]
  exact mul_nonneg (mul_nonneg hp (by linarith))
    (mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hf))

/-- A decreasing completion in the capped count is negatively associated
with every increasing payoff of the completed score. -/
theorem one_assoc (p b : ℝ) (hp : 0 ≤ p) (ht : p < 1) (hb : 0 ≤ b)
    (n : ℕ) (g : ℕ → ℝ) (f : ℝ → ℝ)
    (hg : Antitone g) (hf : Monotone f) (c : ℕ) (x : ℝ) :
    one p b n (fun i y => g i*f y) c x ≤
      oneCount p n g c * oneScore p b n f x := by
  induction n generalizing c x with
  | zero =>
    simp only [one, oneCount, oneScore]
    exact le_of_eq (by ring)
  | succ n ih =>
    have hc := (count_le_base p hp ht n g hg (c+1)).trans (hg (Nat.le_succ c))
    have hx := (hf (le_add_of_nonneg_right hb)).trans
      (score_ge_base p b hp ht hb n f hf (x+b))
    rw [one, oneCount, oneScore]
    calc
      _ ≤ (1-p)*(g c*f x)+p*(oneCount p n g (c+1)*oneScore p b n f (x+b)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (ih (c+1) (x+b)) hp) ((1-p)*(g c*f x))
      _ ≤ _ := two_point p _ _ _ _ hp ht hc hx

/-- The exact moment identity holds at every finite cutoff, even zero.
It includes the constant term, first moment and second moment at once. -/
theorem one_quadratic (p b : ℝ) (hp : 0 ≤ p) (ht : p < 1)
    (n : ℕ) (a u v x : ℝ) :
    oneScore p b n (fun y => a*y^2+u*y+v) x =
      a*((x+b*mu p)^2+b^2*variance p)+u*(x+b*mu p)+v := by
  have h₁ : (1+p) ≠ 0 := by linarith
  have h₂ : (1-p) ≠ 0 := by linarith
  induction n generalizing x with
  | zero =>
    unfold oneScore prob jump mu variance
    field_simp [h₁,h₂]
    all_goals ring
  | succ n ih =>
    rw [oneScore, ih]
    unfold mu variance
    field_simp [h₂]
    all_goals ring

/-- Unnormalized ordinary finite geometric sum, implemented by a positive
recurrence. It contains exactly the integer points 0,...,n-1. -/
def rawOne (p b : ℝ) : ℕ → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | 0, _, _, _ => 0
  | n+1, F, c, x => F c x+p*rawOne p b n F (c+1) (x+b)

/-- Exact correspondence on any actual integrand supported strictly below
L. The two artificial terminal atoms are multiplied by zero. -/
theorem one_eq_raw (p b : ℝ) (n L : ℕ) (F : ℕ → ℝ → ℝ)
    (hz : ∀ c x, L ≤ c → F c x = 0)
    (c : ℕ) (x : ℝ) (hc : L ≤ c+n) :
    one p b n F c x = (1-p)*rawOne p b n F c x := by
  induction n generalizing c x with
  | zero =>
    have h : L ≤ c := by omega
    simp only [one, rawOne, hz c x h, hz c (x+b*jump p) h, mul_zero, add_zero]
  | succ n ih =>
    rw [one, rawOne, ih (c+1) (x+b) (by omega)]
    ring

theorem rawOne_zero (p b : ℝ) (n L : ℕ) (F : ℕ → ℝ → ℝ)
    (hz : ∀ c x, L ≤ c → F c x = 0) (c : ℕ) (x : ℝ) (hc : L ≤ c) :
    rawOne p b n F c x = 0 := by
  induction n generalizing c x with
  | zero => rfl
  | succ n ih =>
    simp only [rawOne, hz c x hc, ih (c+1) (x+b) (by omega), mul_zero, add_zero]

/-! Products of the completed finite geometric laws. -/

def Good : List (ℝ × ℝ) → Prop
  | [] => True
  | r::rs => 0 ≤ r.1 ∧ r.1 < 1 ∧ 0 ≤ r.2 ∧ Good rs

def count (K : ℕ) : List (ℝ × ℝ) → (ℕ → ℝ) → ℕ → ℝ
  | [], g, c => g c
  | r::rs, g, c => oneCount r.1 K (count K rs g) c

def score (K : ℕ) : List (ℝ × ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | r::rs, f, x => oneScore r.1 r.2 K (score K rs f) x

def joint (K : ℕ) : List (ℝ × ℝ) → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | [], F, c, x => F c x
  | r::rs, F, c, x => one r.1 r.2 K (joint K rs F) c x

def raw (K : ℕ) : List (ℝ × ℝ) → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | [], F, c, x => F c x
  | r::rs, F, c, x => rawOne r.1 r.2 K (raw K rs F) c x

def normalizer : List (ℝ × ℝ) → ℝ
  | [] => 1
  | r::rs => (1-r.1)*normalizer rs

def totalMean : List (ℝ × ℝ) → ℝ
  | [] => 0
  | r::rs => r.2*mu r.1+totalMean rs

def totalVariance : List (ℝ × ℝ) → ℝ
  | [] => 0
  | r::rs => r.2^2*variance r.1+totalVariance rs

theorem normalizer_pos (rs : List (ℝ × ℝ)) (hr : Good rs) :
    0 < normalizer rs := by
  induction rs with
  | nil => norm_num [normalizer]
  | cons r rs ih =>
    exact mul_pos (sub_pos.mpr hr.2.1) (ih hr.2.2.2)

theorem count_antitone_all (K : ℕ) (rs : List (ℝ × ℝ)) (hr : Good rs)
    (g : ℕ → ℝ) (hg : Antitone g) : Antitone (count K rs g) := by
  induction rs with
  | nil => exact hg
  | cons r rs ih =>
    exact count_antitone r.1 hr.1 hr.2.1 K _ (ih hr.2.2.2)

theorem score_monotone_all (K : ℕ) (rs : List (ℝ × ℝ)) (hr : Good rs)
    (f : ℝ → ℝ) (hf : Monotone f) : Monotone (score K rs f) := by
  induction rs with
  | nil => exact hf
  | cons r rs ih =>
    exact score_monotone r.1 r.2 hr.1 hr.2.1 K _ (ih hr.2.2.2)

theorem oneCount_nonneg (p : ℝ) (hp : 0 ≤ p) (ht : p < 1)
    (K : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (c : ℕ) :
    0 ≤ oneCount p K g c := by
  induction K generalizing c with
  | zero => exact hg c
  | succ K ih =>
    exact add_nonneg (mul_nonneg (by linarith) (hg c)) (mul_nonneg hp (ih (c+1)))

theorem count_nonneg (K : ℕ) (rs : List (ℝ × ℝ)) (hr : Good rs)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (c : ℕ) :
    0 ≤ count K rs g c := by
  induction rs generalizing c with
  | nil => exact hg c
  | cons r rs ih =>
    exact oneCount_nonneg r.1 hr.1 hr.2.1 K _ (ih hr.2.2.2) c

theorem product_assoc (K : ℕ) (rs : List (ℝ × ℝ)) (hr : Good rs)
    (g : ℕ → ℝ) (f : ℝ → ℝ) (hg : Antitone g) (hf : Monotone f)
    (c : ℕ) (x : ℝ) :
    joint K rs (fun i y => g i*f y) c x ≤ count K rs g c*score K rs f x := by
  induction rs generalizing c x with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [joint, count, score]
    exact (one_mono r.1 r.2 hr.1 hr.2.1 K _ _
      (fun i y => ih hr.2.2.2 i y) c x).trans
      (one_assoc r.1 r.2 hr.1 hr.2.1 hr.2.2.1 K _ _
        (count_antitone_all K rs hr.2.2.2 g hg)
        (score_monotone_all K rs hr.2.2.2 f hf) c x)

theorem product_quadratic (K : ℕ) (rs : List (ℝ × ℝ)) (hr : Good rs)
    (a u v x : ℝ) :
    score K rs (fun y => a*y^2+u*y+v) x =
      a*((x+totalMean rs)^2+totalVariance rs)+u*(x+totalMean rs)+v := by
  induction rs generalizing a u v x with
  | nil => simp [score, totalMean, totalVariance]
  | cons r rs ih =>
    rw [score, totalMean, totalVariance]
    have he : score K rs (fun y => a*y^2+u*y+v) =
        fun y => a*y^2+(2*a*totalMean rs+u)*y+
          (a*((totalMean rs)^2+totalVariance rs)+u*totalMean rs+v) := by
      funext y
      rw [ih hr.2.2.2]
      ring
    rw [he, one_quadratic r.1 r.2 hr.1 hr.2.1]
    ring

theorem joint_count (K : ℕ) (rs : List (ℝ × ℝ)) (g : ℕ → ℝ)
    (c : ℕ) (x : ℝ) :
    joint K rs (fun i _ => g i) c x = count K rs g c := by
  induction rs generalizing c x with
  | nil => rfl
  | cons r rs ih =>
    rw [joint, count]
    have he : joint K rs (fun i _ => g i) = fun i _ => count K rs g i := by
      funext i y
      exact ih i y
    rw [he, one_count]

theorem raw_zero (K : ℕ) (rs : List (ℝ × ℝ)) (L : ℕ)
    (F : ℕ → ℝ → ℝ) (hz : ∀ c x, L ≤ c → F c x = 0)
    (c : ℕ) (x : ℝ) (hc : L ≤ c) :
    raw K rs F c x = 0 := by
  induction rs generalizing c x with
  | nil => exact hz c x hc
  | cons r rs ih =>
    exact rawOne_zero r.1 r.2 K L _ ih c x hc

/-- Entire completed product equals the original finite positive product
on an actual supported integrand, up to its known scalar normalizer. -/
theorem product_eq_raw (K : ℕ) (rs : List (ℝ × ℝ)) (L : ℕ)
    (F : ℕ → ℝ → ℝ) (hz : ∀ c x, L ≤ c → F c x = 0)
    (hK : L ≤ K) (c : ℕ) (x : ℝ) :
    joint K rs F c x = normalizer rs*raw K rs F c x := by
  induction rs generalizing c x with
  | nil => simp [joint, raw, normalizer]
  | cons r rs ih =>
    rw [joint, raw, normalizer]
    have he : joint K rs F = fun i y => normalizer rs*raw K rs F i y := by
      funext i y
      exact ih i y
    rw [he, one_smul, one_eq_raw r.1 r.2 K L _
      (raw_zero K rs L F hz) c x (by omega)]
    ring

end

#print axioms one_quadratic
#print axioms product_quadratic
#print axioms product_assoc
#print axioms product_eq_raw

end Swarm.BBFM7.FiniteGeometricCompletion
