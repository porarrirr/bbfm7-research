import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite geometric resolvents for the carry-constrained comparison law.
All identities below are finite; no interchange of a derivative and an
infinite series is needed. Signed polynomial-exponential expansions have
an explicit, uniform absolute remainder for every sufficiently large cap. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FiniteGeometricSquare

noncomputable section

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def Quad.eval (q : Quad) (x : ℝ) : ℝ := q.a+q.b*x+q.c*x^2

def Quad.scale (q : Quad) (s : ℝ) : Quad := ⟨s*q.a,s*q.b,s*q.c⟩

def Quad.affine (q : Quad) (a b : ℝ) : Quad :=
  ⟨q.eval a,b*(q.b+2*q.c*a),q.c*b^2⟩

def Quad.absCoeffs (q : Quad) : Quad := ⟨|q.a|,|q.b|,|q.c|⟩

lemma eval_scale (q : Quad) (s x : ℝ) :
    (q.scale s).eval x = s*q.eval x := by
  simp only [Quad.scale,Quad.eval]
  ring

lemma eval_affine (q : Quad) (a b x : ℝ) :
    (q.affine a b).eval x = q.eval (a+b*x) := by
  simp only [Quad.affine,Quad.eval]
  ring

/-- Exact geometric resolvent of a quadratic. Unlike a differentiated
MGF this is a closed algebraic operation on three coefficients. -/
def resolvent (r : ℝ) (q : Quad) : Quad :=
  ⟨q.a/(1-r)+q.b*r/(1-r)^2+q.c*r*(1+r)/(1-r)^3,
    q.b/(1-r)+2*q.c*r/(1-r)^2,q.c/(1-r)⟩

theorem resolvent_step (r : ℝ) (q : Quad) (x : ℝ) (hr : r ≠ 1) :
    (resolvent r q).eval x =
      q.eval x+r*(resolvent r q).eval (x+1) := by
  have hd : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  simp only [resolvent,Quad.eval]
  field_simp [hd]; ring

/-- Exact finite identity, including arbitrary signed q and initial shift. -/
theorem finite_sum_remainder (r : ℝ) (q : Quad) (hr : r ≠ 1)
    (x : ℝ) (n : ℕ) :
    (∑ j ∈ range n, r^j*q.eval (x+(j:ℝ)))+
      r^n*(resolvent r q).eval (x+(n:ℝ)) =
      (resolvent r q).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,pow_succ,
      show x+((n:ℝ)+1)=x+(n:ℝ)+1 by ring]
    calc
      _ = (∑ j ∈ range n, r^j*q.eval (x+(j:ℝ)))+
          r^n*(q.eval (x+(n:ℝ))+r*(resolvent r q).eval (x+(n:ℝ)+1)) := by ring
      _ = _ := by rw [← resolvent_step r q (x+(n:ℝ)) hr]; exact ih

/-- Positivity of the resolvent for an arbitrary shifted square, including
negative shifts. This is a direct completion of the square. -/
theorem square_resolvent (r A B x : ℝ) (hr : r ≠ 1) :
    (resolvent r ⟨A^2,2*A*B,B^2⟩).eval x =
      (A+B*x+B*r/(1-r))^2/(1-r)+B^2*r/(1-r)^3 := by
  have hd : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  simp only [resolvent,Quad.eval]
  field_simp [hd]; ring

theorem square_finite_le (r A B : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) :
    (∑ j ∈ range n, r^j*(A+B*(j:ℝ))^2) ≤
      (A+B*r/(1-r))^2/(1-r)+B^2*r/(1-r)^3 := by
  let q : Quad := ⟨A^2,2*A*B,B^2⟩
  have h := finite_sum_remainder r q (ne_of_lt hr1) 0 n
  have hpos : 0 < 1-r := by linarith
  have he (x : ℝ) : q.eval x = (A+B*x)^2 := by
    simp only [q,Quad.eval]
    ring
  have htail : 0 ≤ r^n*(resolvent r q).eval (0+(n:ℝ)) := by
    rw [show q = (⟨A^2,2*A*B,B^2⟩ : Quad) by rfl,square_resolvent r A B _ (ne_of_lt hr1)]
    positivity
  simp only [zero_add,he] at h
  simp only [zero_add] at htail
  have hupper : (∑ j ∈ range n, r^j*(A+B*(j:ℝ))^2) ≤
      (resolvent r q).eval 0 := by linarith only [h,htail]
  rw [show q = (⟨A^2,2*A*B,B^2⟩ : Quad) by rfl,square_resolvent r A B 0 (ne_of_lt hr1)] at hupper
  simpa only [mul_zero,add_zero] using hupper

lemma resolvent_linear (r : ℝ) (q : Quad) (x : ℝ) :
    (resolvent r q).eval x =
      q.a*(1/(1-r))+
      q.b*(x/(1-r)+r/(1-r)^2)+
      q.c*(x^2/(1-r)+2*x*r/(1-r)^2+r*(1+r)/(1-r)^3) := by
  simp only [resolvent,Quad.eval]
  ring

lemma resolvent_abs (r : ℝ) (q : Quad) (x : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hx : 0 ≤ x) :
    |(resolvent r q).eval x| ≤ (resolvent r q.absCoeffs).eval x := by
  have hd : 0 < 1-r := by linarith
  let U : ℝ := 1/(1-r)
  let V : ℝ := x/(1-r)+r/(1-r)^2
  let W : ℝ := x^2/(1-r)+2*x*r/(1-r)^2+r*(1+r)/(1-r)^3
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  rw [resolvent_linear,resolvent_linear]
  change abs (q.a*U+q.b*V+q.c*W) ≤ abs q.a*U+abs q.b*V+abs q.c*W
  calc
    _ ≤ abs (q.a*U+q.b*V)+abs (q.c*W) := abs_add_le _ _
    _ ≤ (abs (q.a*U)+abs (q.b*V))+abs (q.c*W) := add_le_add_left (abs_add_le _ _) _
    _ = _ := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hU,abs_of_nonneg hV,abs_of_nonneg hW]

/-- For every n >= K, the same explicit error at K bounds the signed
remainder at n. No summability or convergence premise occurs. -/
theorem uniform_term_remainder (r : ℝ) (q : Quad)
    (hr : 0 ≤ r) (hr1 : r < 1) (K n : ℕ) (hKn : K ≤ n) :
    |r^n*(resolvent r q).eval (n:ℝ)| ≤
      r^K*(resolvent r q.absCoeffs).eval (K:ℝ) := by
  let E (j : ℕ) := r^j*(resolvent r q.absCoeffs).eval (j:ℝ)
  have hs (j : ℕ) : E (j+1) ≤ E j := by
    have h := resolvent_step r q.absCoeffs (j:ℝ) (ne_of_lt hr1)
    have hq : 0 ≤ q.absCoeffs.eval (j:ℝ) := by
      simp only [Quad.absCoeffs,Quad.eval]
      positivity
    change r^(j+1)*(resolvent r q.absCoeffs).eval ((j+1:ℕ):ℝ) ≤
      r^j*(resolvent r q.absCoeffs).eval (j:ℝ)
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h,hq]) (pow_nonneg hr _)
  have hm : E n ≤ E K := by
    induction n, hKn using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hs j).trans ih
  calc
    _ = r^n*|(resolvent r q).eval (n:ℝ)| := by rw [abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    _ ≤ E n := mul_le_mul_of_nonneg_left
      (resolvent_abs r q (n:ℝ) hr hr1 (Nat.cast_nonneg _)) (pow_nonneg hr _)
    _ ≤ _ := hm

structure Term where
  r : ℝ
  q : Quad

def Term.eval (t : Term) (j : ℕ) : ℝ := t.r^j*t.q.eval (j:ℝ)

def density : List Term → ℕ → ℝ
  | [],_ => 0
  | t::ts,j => t.eval j+density ts j

def closedTotal : List Term → ℝ
  | [] => 0
  | t::ts => (resolvent t.r t.q).eval 0+closedTotal ts

def errorAt (K : ℕ) : List Term → ℝ
  | [] => 0
  | t::ts => t.r^K*(resolvent t.r t.q.absCoeffs).eval (K:ℝ)+errorAt K ts

theorem density_append (as bs : List Term) (j : ℕ) :
    density (as++bs) j = density as j+density bs j := by
  induction as with
  | nil => simp [density]
  | cons t ts ih => simp only [List.cons_append,density,ih,add_assoc]

/-- The signed finite expansion has a uniform closed error interval. -/
theorem density_uniform_error (ts : List Term)
    (hr : ∀ t ∈ ts, 0 ≤ t.r ∧ t.r < 1) (K n : ℕ) (hKn : K ≤ n) :
    |(∑ j ∈ range n, density ts j)-closedTotal ts| ≤ errorAt K ts := by
  induction ts with
  | nil => simp [density,closedTotal,errorAt]
  | cons t ts ih =>
    have ht := hr t (by simp)
    have hts : ∀ u ∈ ts, 0 ≤ u.r ∧ u.r < 1 := fun u hu => hr u (by simp [hu])
    have he := finite_sum_remainder t.r t.q (ne_of_lt ht.2) 0 n
    simp only [zero_add] at he
    have hterm : |(∑ j ∈ range n,t.eval j)-(resolvent t.r t.q).eval 0| ≤
        t.r^K*(resolvent t.r t.q.absCoeffs).eval (K:ℝ) := by
      have hx : (∑ j ∈ range n,t.eval j)-(resolvent t.r t.q).eval 0 =
          -(t.r^n*(resolvent t.r t.q).eval (n:ℝ)) := by
        simp only [Term.eval]
        linarith only [he]
      rw [hx,abs_neg]
      exact uniform_term_remainder t.r t.q ht.1 ht.2 K n hKn
    simp only [density,sum_add_distrib,closedTotal,errorAt]
    rw [show (∑ j ∈ range n,t.eval j)+(∑ j ∈ range n,density ts j)-
          ((resolvent t.r t.q).eval 0+closedTotal ts) =
        ((∑ j ∈ range n,t.eval j)-(resolvent t.r t.q).eval 0)+
          ((∑ j ∈ range n,density ts j)-closedTotal ts) by ring]
    exact (abs_add_le _ _).trans (add_le_add hterm (ih hts))

/-- Add a carry level with the exact constraint j <= 2*l+eps.
The two terms are computed solely by rational algebra on coefficients. -/
def carryOne (r : ℝ) (eps : ℕ) (t : Term) : List Term :=
  let Q := resolvent t.r t.q
  [⟨r,⟨Q.eval 0,0,0⟩⟩,
    ⟨r*t.r^2,(Q.affine ((eps:ℝ)+1) 2).scale (-t.r^(eps+1))⟩]

def carry (r : ℝ) (eps : ℕ) : List Term → List Term
  | [] => []
  | t::ts => carryOne r eps t ++ carry r eps ts

theorem carryOne_eval (r : ℝ) (eps l : ℕ) (t : Term) (hr : t.r ≠ 1) :
    density (carryOne r eps t) l =
      r^l*(∑ j ∈ range (2*l+eps+1),t.eval j) := by
  have h := finite_sum_remainder t.r t.q hr 0 (2*l+eps+1)
  simp only [zero_add] at h
  have hp : t.r^(eps+1)*t.r^(2*l) = t.r^(2*l+eps+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hx : (eps:ℝ)+1+2*(l:ℝ) = ((2*l+eps+1:ℕ):ℝ) := by
    push_cast
    ring
  calc
    _ = r^l*(resolvent t.r t.q).eval 0+
        (r*t.r^2)^l*(-t.r^(eps+1))*
          (resolvent t.r t.q).eval ((eps:ℝ)+1+2*(l:ℝ)) := by
      simp only [carryOne,density,Term.eval,eval_scale,eval_affine,add_zero]
      change r^l*(⟨(resolvent t.r t.q).eval 0,0,0⟩ : Quad).eval (l:ℝ)+
        (r*t.r^2)^l*((-t.r^(eps+1))*(resolvent t.r t.q).eval ((eps:ℝ)+1+2*(l:ℝ))) = _
      simp only [Quad.eval,zero_mul,add_zero]
      ring
    _ = r^l*((resolvent t.r t.q).eval 0-
        t.r^(2*l+eps+1)*(resolvent t.r t.q).eval ((2*l+eps+1:ℕ):ℝ)) := by
      rw [hx,mul_pow,← pow_mul,← hp]
      ring
    _ = _ := by
      congr 1
      simp only [Term.eval]
      linarith only [h]

theorem carry_eval (r : ℝ) (eps l : ℕ) (ts : List Term)
    (hr : ∀ t ∈ ts, t.r ≠ 1) :
    density (carry r eps ts) l =
      r^l*(∑ j ∈ range (2*l+eps+1),density ts j) := by
  induction ts with
  | nil => simp [carry,density]
  | cons t ts ih =>
    rw [carry,density_append,carryOne_eval r eps l t (hr t (by simp)),
      ih (fun u hu => hr u (by simp [hu]))]
    simp only [density,sum_add_distrib,mul_add]

/-- A closed interval for any finite cap of the exact carry density,
not merely for a selected sampled cap. -/
theorem carry_uniform_error (r : ℝ) (eps K n : ℕ) (ts : List Term)
    (h : ∀ t ∈ ts, t.r ≠ 1)
    (hnew : ∀ t ∈ carry r eps ts, 0 ≤ t.r ∧ t.r < 1) (hKn : K ≤ n) :
    |(∑ l ∈ range n, r^l*(∑ j ∈ range (2*l+eps+1),density ts j))-
      closedTotal (carry r eps ts)| ≤ errorAt K (carry r eps ts) := by
  have he := density_uniform_error (carry r eps ts) hnew K n hKn
  simpa only [carry_eval r eps _ ts h] using he

end

#print axioms finite_sum_remainder
#print axioms square_finite_le
#print axioms uniform_term_remainder
#print axioms density_uniform_error
#print axioms carry_eval
#print axioms carry_uniform_error

end Swarm.BBFM7.FiniteGeometricSquare
