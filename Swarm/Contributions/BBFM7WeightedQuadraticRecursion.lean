import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Exact finite first/second moment recursion after reweighting only
the original source root.  No independent lag model, assumed moment
bound, or infinite geometric series is used.  The two moments are
propagated together to preserve the smaller first-moment cross term. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.WeightedQuadraticRecursion

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss

noncomputable section
set_option maxHeartbeats 2000000

def geomFirst (r : ℝ) : ℝ := r / (1-r)

def geomSecond (r : ℝ) : ℝ := r*(1+r)/(1-r)^2

lemma geomFirst_nonneg (r : ℝ) (hr : 0 ≤ r) (hR : r < 1) :
    0 ≤ geomFirst r := div_nonneg hr (by linarith)

lemma finite_geom_bounds (w : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (hr : 0 ≤ r) (hR : r < 1) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, w (i+1) ≤ r*w i) :
    weighted w (fun i => (i:ℝ)) (n+1) ≤
        geomFirst r * weighted w (fun _ => 1) (n+1) ∧
    weighted w (fun i => (i:ℝ)^2) (n+1) ≤
        geomSecond r * weighted w (fun _ => 1) (n+1) := by
  have hd : 0 < 1-r := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ r*weighted w (fun _ => 1) (n+1) :=
        first_moment_payment w r n hr hw hs
      _ = (1-r)*(geomFirst r*weighted w (fun _ => 1) (n+1)) := by
        unfold geomFirst
        field_simp [hd.ne']
  · apply le_of_mul_le_mul_left _ (show 0 < (1-r)^2 by positivity)
    calc
      _ ≤ r*(1+r)*weighted w (fun _ => 1) (n+1) :=
        second_moment_payment w r n hr hR.le hw hs
      _ = (1-r)^2*(geomSecond r*weighted w (fun _ => 1) (n+1)) := by
        unfold geomSecond
        field_simp [hd.ne']

/-- Propagate both moments through the actual conditional law, with its
literal integer offset, before applying the binary floor estimate. -/
theorem conditional_geom_moments (m a b : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 < z) :
    conditional m a b z (fun l => (l:ℝ)) ≤
        ((m-a:ℕ):ℝ)+geomFirst (rho z) ∧
    conditional m a b z (fun l => (l:ℝ)^2) ≤
        ((m-a:ℕ):ℝ)^2+2*((m-a:ℕ):ℝ)*geomFirst (rho z)+geomSecond (rho z) := by
  let w := excessWeight m a b z
  let n := a-b+1
  let W := weighted w (fun _ => 1) n
  let c : ℝ := ((m-a:ℕ):ℝ)
  have hW : 0 < W := normalizer_pos m a b ha z hz.le
  have h := finite_geom_bounds w (rho z) (a-b) (rho_nonneg z)
    (rho_lt_one z hz) (excessWeight_nonneg m a b z hz.le)
    (excessWeight_step m a b ha z hz)
  change weighted w (fun i => (i:ℝ)) n ≤ geomFirst (rho z)*W ∧
    weighted w (fun i => (i:ℝ)^2) n ≤ geomSecond (rho z)*W at h
  constructor
  · change weighted w (fun i => ((m-a+i:ℕ):ℝ)) n / W ≤ _
    apply (div_le_iff₀ hW).2
    simp only [Nat.cast_add, weighted_add]
    rw [weighted_const w n c]
    change c*W+weighted w (fun i => (i:ℝ)) n ≤ (c+geomFirst (rho z))*W
    linarith only [h.1]
  · change weighted w (fun i => ((m-a+i:ℕ):ℝ)^2) n / W ≤ _
    apply (div_le_iff₀ hW).2
    have he : (fun i : ℕ => ((m-a+i:ℕ):ℝ)^2) =
        (fun i : ℕ => c^2+2*c*(i:ℝ)+(i:ℝ)^2) := by
      funext i
      dsimp [c]
      push_cast
      ring
    rw [he]
    simp only [weighted_add, weighted_scale]
    rw [weighted_const w n (c^2)]
    change c^2*W+(2*c)*weighted w (fun i => (i:ℝ)) n+
      weighted w (fun i => (i:ℝ)^2) n ≤
        (c^2+2*c*geomFirst (rho z)+geomSecond (rho z))*W
    have hh := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 2*c by dsimp [c]; positivity)
    linarith only [hh,h.2]

theorem child_geom_moments (m l : ℕ) (hl : l ≤ m) (z : ℝ) (hz : 0 < z) :
    conditional (m/2) ((m-l)/2) 0 z (fun j => (j:ℝ)) ≤
      (1/2)*(l:ℝ)+(1/2+geomFirst (rho z)) ∧
    conditional (m/2) ((m-l)/2) 0 z (fun j => (j:ℝ)^2) ≤
      (1/4)*(l:ℝ)^2+(1/2+geomFirst (rho z))*(l:ℝ)+
        (1/4+geomFirst (rho z)+geomSecond (rho z)) := by
  have h := conditional_geom_moments (m/2) ((m-l)/2) 0 (by omega) z hz
  let c : ℝ := ((m/2-(m-l)/2:ℕ):ℝ)
  have hn : 2*(m/2-(m-l)/2) ≤ l+1 := by omega
  have hc' : 2*c ≤ (l:ℝ)+1 := by
    dsimp [c]
    exact_mod_cast hn
  have hc : c ≤ ((l:ℝ)+1)/2 := by linarith
  have hcn : 0 ≤ c := by dsimp [c]; positivity
  have hsq := mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ ((l:ℝ)+1)/2+c by positivity)
  have hg := geomFirst_nonneg (rho z) (rho_nonneg z) (rho_lt_one z hz)
  have hcross := mul_le_mul_of_nonneg_right hc hg
  change _ ≤ c+geomFirst (rho z) ∧
    _ ≤ c^2+2*c*geomFirst (rho z)+geomSecond (rho z) at h
  exact ⟨by linarith only [h.1,hc], by nlinarith only [h.2,hsq,hcross]⟩

/-- Unnormalized marginal of a retained level after weighting the root
by q^L_0.  The child law is the unchanged protected source law. -/
def rootMarginal : ℕ → ℕ → ℝ → ℝ → (ℕ → ℝ) → ℝ
  | 0, m, z, q, f => conditional m m 0 z (fun l => q^l*f l)
  | i+1, m, z, q, f =>
      conditional m m 0 z (fun l => q^l*
        pathExpect i (m/2) ((m-l)/2) 0 (z^2) f)

def rootMass (m : ℕ) (z q : ℝ) : ℝ :=
  rootMarginal 0 m z q (fun _ => 1)

theorem rootMarginal_eq_joint (d i m : ℕ) (hi : i < d) (z q : ℝ)
    (_hz : 0 ≤ z) (f : ℕ → ℝ) :
    jointExpect d m m 0 z (fun l => q^(l 0)*f (l i)) =
      rootMarginal i m z q f := by
  cases d with
  | zero => omega
  | succ d =>
    cases i with
    | zero =>
      simp only [jointExpect, consLag, rootMarginal]
      apply congrArg (conditional m m 0 z)
      funext l
      exact joint_const d (m/2) ((m-l)/2) 0 (by omega) (z^2)
        (sq_nonneg z) (q^l*f l)
    | succ i =>
      simp only [jointExpect, consLag, rootMarginal]
      apply congrArg (conditional m m 0 z)
      funext l
      rw [joint_scale d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z),
        joint_marginal d i (m/2) ((m-l)/2) 0 (by omega) (by omega)
          (z^2) (sq_nonneg z)]

lemma joint_rootMass (d m : ℕ) (hd : 0 < d) (z q : ℝ) (hz : 0 ≤ z) :
    jointExpect d m m 0 z (fun l => q^(l 0)) = rootMass m z q := by
  simpa only [mul_one,rootMass] using
    rootMarginal_eq_joint d 0 m hd z q hz (fun _ => 1)

lemma rootMarginal_append (i m : ℕ) (z q : ℝ) (f : ℕ → ℝ) :
    rootMarginal (i+1) m z q f =
      rootMarginal i m z q (fun l =>
        conditional (levelRow i m/2) ((levelRow i m-l)/2) 0
          ((levelTilt i z)^2) f) := by
  cases i with
  | zero => rfl
  | succ i => simp only [rootMarginal,path_append,levelRow,levelTilt]

lemma rootMarginal_mono (i m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (f g : ℕ → ℝ) (h : ∀ l ≤ levelRow i m, f l ≤ g l) :
    rootMarginal i m z q f ≤ rootMarginal i m z q g := by
  cases i with
  | zero =>
    simp only [rootMarginal]
    apply conditional_mono m m 0 le_rfl z hz
    intro l hl
    exact mul_le_mul_of_nonneg_left (h l hl) (pow_nonneg hq _)
  | succ i =>
    simp only [rootMarginal]
    apply conditional_mono m m 0 le_rfl z hz
    intro l _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
    exact path_mono i (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) f g h

lemma rootMarginal_linear (i m : ℕ) (z q : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (A B C : ℝ) :
    rootMarginal i m z q (fun l => A*f l+B*g l+C) =
      A*rootMarginal i m z q f+B*rootMarginal i m z q g+C*rootMass m z q := by
  let d := i+1
  have hi : i < d := by dsimp [d]; omega
  rw [← rootMarginal_eq_joint d i m hi z q hz (fun l => A*f l+B*g l+C),
      ← rootMarginal_eq_joint d i m hi z q hz f,
      ← rootMarginal_eq_joint d i m hi z q hz g,
      ← joint_rootMass d m (by dsimp [d]; omega) z q hz]
  have he : (fun l : ℕ → ℕ => q^(l 0)*(A*f (l i)+B*g (l i)+C)) =
      (fun l => A*(q^(l 0)*f (l i))+B*(q^(l 0)*g (l i))+C*q^(l 0)) := by
    funext l
    ring
  rw [he]
  simp only [AggregateLoss.joint_add d m m 0 le_rfl z hz,
    joint_scale d m m 0 le_rfl z hz]

def rootWeight (m : ℕ) (z q : ℝ) (i : ℕ) : ℝ :=
  excessWeight m m 0 z i * q^i

lemma rootWeight_step (m : ℕ) (z q : ℝ) (hz : 0 < z) (hq : 0 ≤ q) (i : ℕ) :
    rootWeight m z q (i+1) ≤ (rho z*q)*rootWeight m z q i := by
  unfold rootWeight
  rw [pow_succ]
  calc
    _ ≤ (rho z*excessWeight m m 0 z i)*(q^i*q) :=
      mul_le_mul_of_nonneg_right (excessWeight_step m m 0 le_rfl z hz i)
        (mul_nonneg (pow_nonneg hq _) hq)
    _ = _ := by ring

lemma rootMarginal_zero (m : ℕ) (z q : ℝ) (f : ℕ → ℝ) :
    rootMarginal 0 m z q f =
      weighted (rootWeight m z q) f (m+1) /
        weighted (excessWeight m m 0 z) (fun _ => 1) (m+1) := by
  simp only [rootMarginal,conditional,Nat.sub_self,zero_add,Nat.sub_zero]
  congr 1
  unfold weighted rootWeight
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem root_geom_moments (m : ℕ) (z q : ℝ) (hz : 0 < z) (hq : 0 ≤ q)
    (hR : rho z*q < 1) :
    rootMarginal 0 m z q (fun i => (i:ℝ)) ≤ geomFirst (rho z*q)*rootMass m z q ∧
    rootMarginal 0 m z q (fun i => (i:ℝ)^2) ≤ geomSecond (rho z*q)*rootMass m z q := by
  have h := finite_geom_bounds (rootWeight m z q) (rho z*q) m
    (mul_nonneg (rho_nonneg z) hq) hR
    (fun i => mul_nonneg (excessWeight_nonneg m m 0 z hz.le i) (pow_nonneg hq i))
    (rootWeight_step m z q hz hq)
  have hW : 0 < weighted (excessWeight m m 0 z) (fun _ => 1) (m+1) := by
    simpa only [Nat.sub_zero] using normalizer_pos m m 0 le_rfl z hz.le
  unfold rootMass
  simp only [rootMarginal_zero, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h.1 hW.le,div_le_div_of_nonneg_right h.2 hW.le⟩

def firstBudget (z q : ℝ) : ℕ → ℝ
  | 0 => geomFirst (rho z*q)
  | i+1 => (1/2)*firstBudget z q i+1/2+geomFirst (rho (levelTilt (i+1) z))

def secondBudget (z q : ℝ) : ℕ → ℝ
  | 0 => geomSecond (rho z*q)
  | i+1 => (1/4)*secondBudget z q i+
      (1/2+geomFirst (rho (levelTilt (i+1) z)))*firstBudget z q i+
      (1/4+geomFirst (rho (levelTilt (i+1) z))+geomSecond (rho (levelTilt (i+1) z)))

/-- Simultaneous first/second moment closure for EVERY retained level of
the root-reweighted actual source, without a moment hypothesis. -/
theorem root_weighted_all_depth (i m : ℕ) (z q : ℝ) (hz : 0 < z)
    (hz1 : z ≤ 1) (hq : 0 ≤ q) (hR : rho z*q < 1) :
    rootMarginal i m z q (fun j => (j:ℝ)) ≤ firstBudget z q i*rootMass m z q ∧
    rootMarginal i m z q (fun j => (j:ℝ)^2) ≤ secondBudget z q i*rootMass m z q := by
  induction i with
  | zero => exact root_geom_moments m z q hz hq hR
  | succ i ih =>
    let t := (levelTilt i z)^2
    have ht : 0 < t := sq_pos_of_pos (levelTilt_range i z hz hz1).1
    let A := geomFirst (rho t)
    let B := geomSecond (rho t)
    have hA : 0 ≤ A := geomFirst_nonneg (rho t) (rho_nonneg t) (rho_lt_one t ht)
    have h1 := rootMarginal_mono i m z q hz.le hq
      (fun l => conditional (levelRow i m/2) ((levelRow i m-l)/2) 0 t (fun j => (j:ℝ)))
      (fun l => 0*(l:ℝ)^2+(1/2)*(l:ℝ)+(1/2+A)) (by
        intro l hl
        simpa only [zero_mul,zero_add] using (child_geom_moments (levelRow i m) l hl t ht).1)
    rw [rootMarginal_linear i m z q hz.le (fun l => (l:ℝ)^2)
      (fun l => (l:ℝ)) 0 (1/2) (1/2+A)] at h1
    have h2 := rootMarginal_mono i m z q hz.le hq
      (fun l => conditional (levelRow i m/2) ((levelRow i m-l)/2) 0 t (fun j => (j:ℝ)^2))
      (fun l => (1/4)*(l:ℝ)^2+(1/2+A)*(l:ℝ)+(1/4+A+B)) (by
        intro l hl
        exact (child_geom_moments (levelRow i m) l hl t ht).2)
    rw [rootMarginal_linear i m z q hz.le (fun l => (l:ℝ)^2)
      (fun l => (l:ℝ)) (1/4) (1/2+A) (1/4+A+B)] at h2
    change rootMarginal (i+1) m z q (fun j => (j:ℝ)) ≤ _ ∧
      rootMarginal (i+1) m z q (fun j => (j:ℝ)^2) ≤ _
    rw [rootMarginal_append,rootMarginal_append]
    simp only [firstBudget,secondBudget,levelTilt_step]
    change _ ≤ ((1/2)*firstBudget z q i+1/2+A)*rootMass m z q ∧
      _ ≤ ((1/4)*secondBudget z q i+(1/2+A)*firstBudget z q i+
        (1/4+A+B))*rootMass m z q
    have hcross := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 1/2+A by linarith)
    exact ⟨by linarith only [h1,ih.1],by linarith only [h2,hcross,ih.2]⟩

/-- Same bounds on the literal jointExpect from the verified source,
not on a newly assumed probability distribution. -/
theorem actual_joint_root_weighted_moments (d i m : ℕ) (hi : i < d)
    (z q : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hq : 0 ≤ q) (hR : rho z*q < 1) :
    jointExpect d m m 0 z (fun l => q^(l 0)*(l i:ℝ)) ≤
        firstBudget z q i*jointExpect d m m 0 z (fun l => q^(l 0)) ∧
    jointExpect d m m 0 z (fun l => q^(l 0)*(l i:ℝ)^2) ≤
        secondBudget z q i*jointExpect d m m 0 z (fun l => q^(l 0)) := by
  have hm1 := rootMarginal_eq_joint d i m hi z q hz.le (fun x => (x : ℝ))
  have hm2 := rootMarginal_eq_joint d i m hi z q hz.le (fun x => (x : ℝ)^2)
  rw [hm1, hm2, joint_rootMass d m (by omega) z q hz.le]
  exact root_weighted_all_depth i m z q hz hz1 hq hR

/-- Pure scaled recursion invariant used for the unbounded dyadic tail:
if the root-scaled first and second budgets are at most one, the exact
child recursion stays at most one.  The constants are deliberately
rational; the cell proof need not use square roots until the final L2
payment. -/
theorem scaled_step_invariant (A B p t e E : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1/10) (ht : 0 ≤ t) (ht1 : t ≤ 1/5)
    (he : 0 ≤ e) (he1 : e ≤ 5/9) (_hE : 0 ≤ E) (hE1 : E ≤ 50/81) :
    t*A+(p/2+e) ≤ 1 ∧
    t^2*B+2*t*(p/2+e)*A+(p^2/4+p*e+E) ≤ 1 := by
  have h0 := mul_le_mul ht1 hA1 hA (by norm_num : (0:ℝ) ≤ 1/5)
  have hs : p/2+e ≤ 109/180 := by linarith
  have hs0 : 0 ≤ p/2+e := by positivity
  have hts := mul_le_mul ht1 hs hs0 (by norm_num : (0:ℝ) ≤ 1/5)
  have hta := mul_le_mul hts hA1 hA (by norm_num : (0:ℝ) ≤ (1/5)*(109/180))
  have htt := mul_le_mul ht1 ht1 ht (by norm_num : (0:ℝ) ≤ 1/5)
  have htb := mul_le_mul htt hB1 hB (by norm_num : (0:ℝ) ≤ (1/5)*(1/5))
  have hpp := mul_le_mul hp1 hp1 hp (by norm_num : (0:ℝ) ≤ 1/10)
  have hpe := mul_le_mul hp1 he1 he (by norm_num : (0:ℝ) ≤ 1/10)
  constructor
  · linarith only [h0,hs]
  · nlinarith only [hta,htb,hpp,hpe,hE1]

#print axioms actual_joint_root_weighted_moments
#print axioms scaled_step_invariant

end

end Swarm.BBFM7.WeightedQuadraticRecursion
