import Mathlib.Tactic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The explicit scalar variance budget of #158, section 2.
The finite comparisons are closed rational propositions; the infinite tail
uses polynomial telescoping and an inductive exponential bound.
-/

namespace Swarm.BBFM7.JointEdgeBudget

open Finset

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def Y : ℚ := 2/15

def rsum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => rsum f n + f n

lemma rsum_eq (f : ℕ → ℚ) (n : ℕ) : rsum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [rsum]
  | succ n ih => rw [rsum, sum_range_succ, ih]

lemma rsum_mono (f g : ℕ → ℚ) (n : ℕ)
    (h : ∀ i < n, f i ≤ g i) : rsum f n ≤ rsum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rsum, rsum]
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

lemma rsum_split (f : ℕ → ℚ) (n m : ℕ) :
    rsum f (n+m) = rsum f n + rsum (fun i => f (n+i)) m := by
  induction m with
  | zero => simp [rsum]
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega, rsum, ih, rsum]
    ring

lemma rsum_mul (a : ℚ) (f : ℕ → ℚ) (n : ℕ) :
    rsum (fun i => a*f i) n = a*rsum f n := by
  induction n with
  | zero => simp [rsum]
  | succ n ih => rw [rsum, rsum, ih]; ring

lemma Y_pos : 0 < Y := by norm_num [Y]
lemma Y_lt_one : Y < 1 := by norm_num [Y]
lemma Ypow_nonneg (n : ℕ) : 0 ≤ Y^n := pow_nonneg Y_pos.le n

lemma geom (n : ℕ) : (1-Y)*rsum (fun i => Y^i) n = 1-Y^n := by
  induction n with
  | zero => simp [rsum]
  | succ n ih => rw [rsum, mul_add, ih, pow_succ]; ring

lemma geom_le (n : ℕ) : rsum (fun i => Y^i) n ≤ 1/(1-Y) := by
  have h := geom n
  apply (le_div_iff₀ (sub_pos.mpr Y_lt_one)).2
  nlinarith only [h, Ypow_nonneg n]

/-- Polynomial potential whose discrete geometric difference is
exactly 35+16l². -/
def potential (x : ℚ) : ℚ := (240/13)*x^2+(960/169)*x+96885/2197

lemma potential_nonneg (x : ℚ) (hx : 0 ≤ x) : 0 ≤ potential x := by
  unfold potential
  positivity

lemma potential_step (x : ℚ) :
    potential x - Y*potential (x+1) = 35+16*x^2 := by
  unfold potential Y
  ring

lemma poly_sum_identity (n : ℕ) :
    rsum (fun i => Y^i*(35+16*(i : ℚ)^2)) n +
      Y^n*potential (n : ℚ) = potential 0 := by
  induction n with
  | zero => simp [rsum]
  | succ n ih =>
    rw [rsum, pow_succ, Nat.cast_succ]
    have h := congrArg (fun x : ℚ => Y^n*x) (potential_step (n : ℚ))
    have h' : Y^n*potential (n : ℚ) - Y^(n+1)*potential ((n : ℚ)+1) =
        Y^n*(35+16*(n : ℚ)^2) := by
      calc
        _ = Y^n*(potential (n : ℚ)-Y*potential ((n : ℚ)+1)) := by ring
        _ = _ := h
    linarith only [ih,h']

lemma poly_sum_bound (n : ℕ) :
    rsum (fun i => Y^i*(35+16*(i : ℚ)^2)) n ≤ 45 := by
  have h := poly_sum_identity n
  have hp := mul_nonneg (Ypow_nonneg n)
    (potential_nonneg (n : ℚ) (by positivity))
  have h0 : potential 0 ≤ 45 := by norm_num [potential]
  linarith only [h,hp,h0]

def gap (k l : ℕ) : ℚ := (k : ℚ)-2*(l : ℚ)

/-- This is k² times the individual variance summand of #158,
before multiplying by the geometric weight Y^l. -/
def scaledTerm (k l : ℕ) : ℚ :=
  ((k : ℚ)/gap k l)^2 *
    (2*(k : ℚ)^2/(gap k l*(gap k l+1))+
      (k : ℚ)/(4*gap k l)+1/64+4*(l : ℚ)^2)

def count (k : ℕ) : ℕ := (k-1)/2+1

def scaledVar (k : ℕ) : ℚ :=
  rsum (fun l => Y^l*scaledTerm k l) (count k)

def varianceBudget (k : ℕ) : ℚ := scaledVar k/(k : ℚ)^2

def boundary (k : ℕ) : ℚ := Y^((k+1)/2)/(1-Y)

def meanLower (k : ℕ) : ℚ := (1-Y)*(1-9/(8*(k : ℚ)))

def pays (k : ℕ) (eta : ℚ) : Prop :=
  (k : ℚ)*varianceBudget k+((k : ℚ)+1)*boundary k ≤
    (1-eta)*(meanLower k)^2

lemma small_scaled_term (k l : ℕ) (hk : 0 < k) (hl : 4*l ≤ k) :
    scaledTerm k l ≤ 35+16*(l : ℚ)^2 := by
  have hkq : 0 < (k : ℚ) := by exact_mod_cast hk
  have hlq : 4*(l : ℚ) ≤ (k : ℚ) := by exact_mod_cast hl
  have hh : (k : ℚ)/2 ≤ gap k l := by unfold gap; linarith
  have hp : 0 < gap k l := by linarith
  have hratio : (k : ℚ)/gap k l ≤ 2 := by
    apply (div_le_iff₀ hp).2
    linarith
  have hratio0 : 0 ≤ (k : ℚ)/gap k l := by positivity
  have hsq : ((k : ℚ)/gap k l)^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hratio)
      (show 0 ≤ 2+(k : ℚ)/gap k l by linarith)]
  have hd : 0 < gap k l*(gap k l+1) := mul_pos hp (by linarith)
  have hprod := mul_le_mul hh (show (k : ℚ)/2 ≤ gap k l+1 by linarith)
    (show 0 ≤ (k : ℚ)/2 by positivity) hp.le
  have h1 : 2*(k : ℚ)^2/(gap k l*(gap k l+1)) ≤ 8 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [hprod]
  have h2 : (k : ℚ)/(4*gap k l) ≤ 1/2 := by
    apply (div_le_iff₀ (show 0 < 4*gap k l by positivity)).2
    linarith
  have hsum : 2*(k : ℚ)^2/(gap k l*(gap k l+1))+
      (k : ℚ)/(4*gap k l)+1/64+4*(l : ℚ)^2 ≤
      35/4+4*(l : ℚ)^2 := by linarith
  unfold scaledTerm
  calc
    _ ≤ ((k : ℚ)/gap k l)^2*(35/4+4*(l : ℚ)^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ 4*(35/4+4*(l : ℚ)^2) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by ring

lemma large_scaled_term (k l : ℕ) (hl : l < count k) (hk : 1 ≤ k) :
    scaledTerm k l ≤ 3*(k : ℚ)^4 := by
  have hi : 2*l+1 ≤ k := by unfold count at hl; omega
  have hiq : 2*(l : ℚ)+1 ≤ (k : ℚ) := by exact_mod_cast hi
  have hkq : 1 ≤ (k : ℚ) := by exact_mod_cast hk
  have hh : 1 ≤ gap k l := by unfold gap; linarith
  have hp : 0 < gap k l := by linarith
  have hratio : (k : ℚ)/gap k l ≤ (k : ℚ) := by
    apply (div_le_iff₀ hp).2
    nlinarith only [mul_nonneg (show 0 ≤ (k : ℚ) by linarith)
      (sub_nonneg.mpr hh)]
  have hratio0 : 0 ≤ (k : ℚ)/gap k l := by positivity
  have hsq : ((k : ℚ)/gap k l)^2 ≤ (k : ℚ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hratio)
      (show 0 ≤ (k : ℚ)+(k : ℚ)/gap k l by linarith)]
  have hd : 2 ≤ gap k l*(gap k l+1) := by
    have h := mul_le_mul hh (show 2 ≤ gap k l+1 by linarith)
      (by norm_num : (0:ℚ) ≤ 2) hp.le
    simpa using h
  have h1 : 2*(k : ℚ)^2/(gap k l*(gap k l+1)) ≤ (k : ℚ)^2 := by
    apply (div_le_iff₀ (show 0 < gap k l*(gap k l+1) by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (k : ℚ))]
  have h2 : (k : ℚ)/(4*gap k l) ≤ (k : ℚ)/4 := by
    apply (div_le_iff₀ (show 0 < 4*gap k l by positivity)).2
    nlinarith only [mul_nonneg (show 0 ≤ (k : ℚ) by linarith)
      (sub_nonneg.mpr hh)]
  have h3 : 4*(l : ℚ)^2 ≤ (k : ℚ)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (k : ℚ)-2*(l : ℚ) by linarith)
      (show 0 ≤ (k : ℚ)+2*(l : ℚ) by positivity)]
  have h4 : (k : ℚ)/4+1/64 ≤ (k : ℚ)^2 := by
    nlinarith only [hkq, mul_nonneg (sub_nonneg.mpr hkq)
      (show 0 ≤ (k : ℚ) by linarith)]
  have hsum : 2*(k : ℚ)^2/(gap k l*(gap k l+1))+
      (k : ℚ)/(4*gap k l)+1/64+4*(l : ℚ)^2 ≤ 3*(k : ℚ)^2 := by
    linarith
  unfold scaledTerm
  calc
    _ ≤ ((k : ℚ)/gap k l)^2*(3*(k : ℚ)^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ (k : ℚ)^2*(3*(k : ℚ)^2) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by ring

/-- The first term of the large-l tail pays the entire geometric tail.
The induction ratio is at most Y*(5/4)^4 < 1. -/
lemma tail_power (b : ℕ) (hb : 32 ≤ b) :
    3*(4*((b : ℚ)+1))^4*Y^(b+1) ≤ 1-Y := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [Y]
  | succ b hb ih =>
    have hbq : 32 ≤ (b : ℚ) := by exact_mod_cast hb
    have hstep : 4*((b : ℚ)+2) ≤ (5/4)*(4*((b : ℚ)+1)) := by linarith
    have hpow := pow_le_pow_left₀ (show 0 ≤ 4*((b : ℚ)+2) by positivity) hstep 4
    have hrat : (5/4 : ℚ)^4*Y ≤ 1 := by norm_num [Y]
    calc
      _ = 3*(4*((b : ℚ)+2))^4*Y^(b+1)*Y := by
        push_cast
        rw [pow_succ Y (b+1)]
        ring
      _ ≤ 3*((5/4)*(4*((b : ℚ)+1)))^4*Y^(b+1)*Y := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
            (Ypow_nonneg _)) Y_pos.le
      _ = ((5/4 : ℚ)^4*Y)*(3*(4*((b : ℚ)+1))^4*Y^(b+1)) := by ring
      _ ≤ 1*(3*(4*((b : ℚ)+1))^4*Y^(b+1)) := by
        have hb0 : 0 ≤ 4*((b : ℚ)+1) := by positivity
        exact mul_le_mul_of_nonneg_right hrat
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hb0 4)) (Ypow_nonneg _))
      _ ≤ 1-Y := by simpa only [one_mul] using ih

lemma tail_start (k : ℕ) (hk : 128 ≤ k) :
    3*(k : ℚ)^4*Y^(k/4+1) ≤ 1-Y := by
  let b := k/4
  have hb : 32 ≤ b := by dsimp [b]; omega
  have hkb : (k : ℚ) ≤ 4*((b : ℚ)+1) := by
    have h : k ≤ 4*(b+1) := by dsimp [b]; omega
    exact_mod_cast h
  have hp := pow_le_pow_left₀ (show 0 ≤ (k : ℚ) by positivity) hkb 4
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℚ) ≤ 3))
    (Ypow_nonneg _)).trans (tail_power b hb)

lemma scaledVar_large (k : ℕ) (hk : 128 ≤ k) : scaledVar k ≤ 46 := by
  let n := k/4+1
  let d := count k - n
  have hn : n ≤ count k := by dsimp [n, count]; omega
  have he : n+d=count k := by dsimp [d]; omega
  have hfirst : rsum (fun l => Y^l*scaledTerm k l) n ≤ 45 := by
    apply le_trans _ (poly_sum_bound n)
    apply rsum_mono
    intro l hl
    have hl' : 4*l ≤ k := by dsimp [n] at hl; omega
    exact mul_le_mul_of_nonneg_left (small_scaled_term k l (by omega) hl')
      (Ypow_nonneg _)
  have hlast : rsum (fun i => Y^(n+i)*scaledTerm k (n+i)) d ≤ 1 := by
    calc
      _ ≤ rsum (fun i => (1-Y)*Y^i) d := by
        apply rsum_mono
        intro i hi
        have hni : n+i < count k := by omega
        calc
          _ ≤ Y^(n+i)*(3*(k : ℚ)^4) :=
            mul_le_mul_of_nonneg_left (large_scaled_term k (n+i) hni (by omega))
              (Ypow_nonneg _)
          _ = (3*(k : ℚ)^4*Y^n)*Y^i := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (tail_start k hk) (Ypow_nonneg _)
      _ = (1-Y)*rsum (fun i => Y^i) d := rsum_mul _ _ _
      _ = 1-Y^d := geom d
      _ ≤ 1 := sub_le_self _ (Ypow_nonneg _)
  unfold scaledVar
  rw [← he, rsum_split]
  linarith only [hfirst,hlast]

lemma pow_antitone (a b : ℕ) (hab : a ≤ b) : Y^b ≤ Y^a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h : Y^d ≤ 1 := pow_le_one₀ Y_pos.le Y_lt_one.le
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_left h (Ypow_nonneg a)).trans_eq (mul_one _)

lemma boundary_large (k : ℕ) (hk : 128 ≤ k) : boundary k ≤ 1/(k : ℚ)^2 := by
  have hkq : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hpow := pow_antitone (k/4+1) ((k+1)/2) (by omega)
  have h := tail_start k hk
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 3*(k : ℚ)^4 by positivity)
  have hk1 : 1 ≤ (k : ℚ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hsmall : (k : ℚ)^2 ≤ 3*(k : ℚ)^4 := by
    have hp : 1 ≤ (k : ℚ)^2 := by nlinarith
    nlinarith only [mul_nonneg (show 0 ≤ 3*(k : ℚ)^2-1 by linarith)
      (sq_nonneg (k : ℚ))]
  have he := mul_le_mul_of_nonneg_right hsmall (Ypow_nonneg ((k+1)/2))
  unfold boundary
  apply (div_le_div_iff₀ (sub_pos.mpr Y_lt_one) (sq_pos_of_pos hkq)).2
  linarith only [h,hmul,he]

lemma mean_large (k : ℕ) (hk : 128 ≤ k) : 5/6 ≤ meanLower k := by
  have hkq : (128:ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hp : 0 < 8*(k : ℚ) := by positivity
  have h : (9:ℚ)/(8*(k : ℚ)) ≤ 9/1024 := by
    apply (div_le_iff₀ hp).2
    linarith
  unfold meanLower Y
  linarith

theorem pays_large (k : ℕ) (hk : 128 ≤ k) : pays k (1/4) := by
  have hkq : (128:ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hp : 0 < (k : ℚ) := by linarith
  have h1 : (k : ℚ)*varianceBudget k ≤ 46/(k : ℚ) := by
    unfold varianceBudget
    have h := scaledVar_large k hk
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      _ = scaledVar k := by field_simp [hp.ne']
      _ ≤ 46 := h
      _ = _ := by field_simp [hp.ne']
  have h2 : ((k : ℚ)+1)*boundary k ≤ 2/(k : ℚ) := by
    calc
      _ ≤ ((k : ℚ)+1)*(1/(k : ℚ)^2) :=
        mul_le_mul_of_nonneg_left (boundary_large k hk) (by positivity)
      _ ≤ (2*(k : ℚ))*(1/(k : ℚ)^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp [hp.ne']
  have h3 : (48:ℚ)/(k : ℚ) ≤ 3/8 := by
    apply (div_le_iff₀ hp).2
    linarith
  have hm := mean_large k hk
  have hs : (5/6 : ℚ)^2 ≤ meanLower k^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ meanLower k+5/6 by linarith)]
  unfold pays
  calc
    _ ≤ 48/(k : ℚ) := by
      have he : (46:ℚ)/(k : ℚ)+2/(k : ℚ)=48/(k : ℚ) := by ring
      linarith only [h1,h2,he]
    _ ≤ 3/8 := h3
    _ ≤ (1-1/4)*meanLower k^2 := by nlinarith only [hs]

/-- Closed exact rational comparison, no external table or native shortcut. -/
theorem pays_eleven : pays 11 (1/32) := by
  norm_num [pays, varianceBudget, boundary, meanLower, scaledVar, count,
    scaledTerm, rsum, gap, Y]

/-- Closed checks for the finite lower range. Ordinary kernel evaluation
is used on each concrete natural index. -/
theorem pays_small (k : ℕ) (hlo : 12 ≤ k) (hhi : k < 128) :
    pays k (1/4) := by
  interval_cases k <;> norm_num [pays, varianceBudget, boundary, meanLower, scaledVar, count,
    scaledTerm, rsum, gap, Y]

theorem pays_from_twelve (k : ℕ) (hk : 12 ≤ k) : pays k (1/4) := by
  by_cases h : k < 128
  · exact pays_small k hk h
  · exact pays_large k (by omega)

theorem pays_from_eleven (k : ℕ) (hk : 11 ≤ k) : pays k (1/32) := by
  by_cases h : k = 11
  · subst k
    exact pays_eleven
  · have hp := pays_from_twelve k (by omega)
    unfold pays at *
    exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end Swarm.BBFM7.JointEdgeBudget

#print axioms Swarm.BBFM7.JointEdgeBudget.pays_from_eleven
#print axioms Swarm.BBFM7.JointEdgeBudget.pays_from_twelve
