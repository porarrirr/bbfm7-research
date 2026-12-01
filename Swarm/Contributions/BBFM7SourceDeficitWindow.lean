import Swarm.Contributions.BBFM7DirectedFiniteDominator
import Swarm.Contributions.BBFM7OuterDependentMoments

/-! A contiguous finite block of the actual excess sequence is dominated
by the clipped product even after averaging over arbitrary preceding
actual levels. Fictitious absent fine levels are padded by zero and
then dominated by adding the corresponding comparator coordinates.
The actual depth is never bounded by the 19-row table. -/

namespace Swarm.BBFM7.SourceDeficitWindow

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open ClippedGeometricLaw ClippedDeficitPayment ExcessDecoder
open OuterDependentMoments

noncomputable section

def trim (n : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i<n then e i else 0

def pad (p : ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i<p then 0 else e (i-p)

lemma trim_zero (e : ℕ → ℕ) : trim 0 e = fun _ => 0 := by
  funext i
  simp [trim]

lemma trim_cons (n e : ℕ) (t : ℕ → ℕ) :
    trim (n+1) (consLag e t) = consLag e (trim n t) := by
  funext i
  cases i with
  | zero => simp [trim,consLag]
  | succ i =>
    simp only [trim,consLag,Nat.succ_lt_succ_iff]

lemma pad_zero (e : ℕ → ℕ) : pad 0 e=e := by
  funext i
  simp [pad]

lemma pad_succ (p : ℕ) (e : ℕ → ℕ) :
    pad (p+1) e = consLag 0 (pad p e) := by
  funext i
  cases i with
  | zero => simp [pad,consLag]
  | succ i => simp only [pad,consLag,Nat.succ_lt_succ_iff,Nat.add_sub_add_right]

theorem actual_excess_const (d m a : ℕ) (z : ℝ)
    (ha : a≤m) (hz : 0≤z) (C : ℝ) :
    actualExcessJoint d m a z (fun _ => C)=C := by
  rw [actualExcessJoint_eq]
  exact joint_const d m a 0 ha z hz C

/-- Exact marginalization of the unused suffix of the actual law. -/
theorem actual_excess_trim (d t m a : ℕ) (z : ℝ)
    (ha : a≤m) (hz : 0≤z) (f : (ℕ → ℕ) → ℝ) :
    actualExcessJoint (d+t) m a z (fun e => f (trim d e)) =
      actualExcessJoint d m a z f := by
  induction d generalizing t m a z f with
  | zero =>
    simp only [trim_zero, actualExcessJoint]
    exact actual_excess_const _ m a z ha hz _
  | succ d ih =>
    rw [show d+1+t=d+t+1 by omega]
    simp only [actualExcessJoint]
    apply congrArg (conditional m a 0 z)
    funext l
    simp only [trim_cons]
    exact ih t (m/2) ((m-l)/2) (z^2) (by omega) (sq_nonneg z)
      (fun e => f (consLag (l-(m-a)) e))

/-- Dominate the selected block under every possible history, and
average over the true prefix. The comparator does not depend on that
history. No conditional independence or coupling premise is needed. -/
theorem actual_block_truncated_le (s d t m a : ℕ) (z : ℝ)
    (ha : a≤m) (hz : 0<z)
    (r : ℕ → ℝ) (K : ℕ → ℕ)
    (hr : ∀ i, 0≤r i)
    (hK : ∀ i<d, levelRow (s+i) m ≤ K i)
    (hR : ∀ i<d, rho (levelTilt (s+i) z) ≤ r i)
    (f : (ℕ → ℕ) → ℝ) (hf : CoordMono f) :
    actualExcessJoint (s+d+t) m a z
      (fun e => f (trim d (fun i => e (s+i)))) ≤ geomJoint d r K f := by
  induction s generalizing m a z with
  | zero =>
    simp only [zero_add]
    rw [actual_excess_trim d t m a z ha hz.le f]
    exact actual_excess_product_le d m a z r K ha hz hr
      (fun i hi => by simpa only [Nat.zero_add] using hK i hi)
      (fun i hi => by simpa only [Nat.zero_add] using hR i hi) f hf
  | succ s ih =>
    rw [show s+1+d+t=s+d+t+1 by omega]
    simp only [actualExcessJoint]
    have h := conditional_mono m a 0 ha z hz.le
      (fun l => actualExcessJoint (s+d+t) (m/2) ((m-l)/2) (z^2)
        (fun e => f (trim d (fun i => consLag (l-(m-a)) e (s+1+i)))))
      (fun _ => geomJoint d r K f) (by
        intro l _
        have he : (fun e : ℕ → ℕ =>
            f (trim d (fun i => consLag (l-(m-a)) e (s+1+i)))) =
            (fun e : ℕ → ℕ => f (trim d (fun i => e (s+i)))) := by
          funext e
          congr 1
          funext i
          unfold trim
          by_cases hi : i<d
          · simp only [hi,ite_true]
            have hsi : s+1+i=s+i+1 := by omega
            rw [hsi]
            rfl
          · simp [hi]
        rw [he]
        apply ih (m/2) ((m-l)/2) (z^2) (by omega) (sq_pos_of_pos hz)
        · intro i hi
          have hh := hK i hi
          simpa only [show s+1+i=s+i+1 by omega,levelRow] using hh
        · intro i hi
          have hh := hR i hi
          simpa only [show s+1+i=s+i+1 by omega,levelTilt] using hh)
    rw [conditional_const m a 0 ha z hz.le] at h
    exact h

/-- Adding absent fine rows to the comparison only increases a monotone
payoff. The absent actual coordinates are zero, not random variables. -/
theorem pad_clip_le (p d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i≤1)
    (f : (ℕ → ℕ) → ℝ) (hf : CoordMono f) :
    clipJoint d (fun i => r (p+i)) (fun i => K (p+i))
      (fun e => f (pad p e)) ≤ clipJoint (p+d) r K f := by
  induction p generalizing r K f with
  | zero => simp only [zero_add,pad_zero,le_refl]
  | succ p ih =>
    rw [show p+1+d=p+d+1 by omega]
    simp only [clipJoint]
    let G : ℕ → ℝ := fun j =>
      clipJoint (p+d) (fun i => r (i+1)) (fun i => K (i+1))
        (fun e => f (consLag j e))
    have h0 : clipJoint d (fun i => r (p+1+i)) (fun i => K (p+1+i))
        (fun e => f (pad (p+1) e)) ≤ G 0 := by
      have h := ih (fun i => r (i+1)) (fun i => K (i+1))
        (fun i => hr (i+1)) (fun i => hr1 (i+1)) (fun e => f (consLag 0 e))
        (fun e e' he => hf _ _ (cons_mono le_rfl he))
      simpa only [pad_succ, G, show ∀ i : ℕ, p+1+i=p+i+1 from fun i => by omega] using h
    have hmono (j : ℕ) : G 0 ≤ G j := by
      apply clipJoint_mono _ _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1))
      intro e
      exact hf _ _ (cons_mono (Nat.zero_le j) (fun _ => le_rfl))
    have hh := clip_mono (r 0) (K 0) (hr 0) (hr1 0) (fun _ => G 0) G hmono
    rw [clip_const] at hh
    exact h0.trans hh

/-- Actual path excess vector for the table: first p missing relative
rows, followed by d present rows starting at actual scale s. -/
def windowExcess (m s p d : ℕ) (l : ℕ → ℕ) : ℕ → ℕ :=
  pad p (trim d (fun i => excessOf m m l (s+i)))

theorem source_window_clipped_le (D m s p d : ℕ) (z : ℝ)
    (hz : 0<z) (hD : s+d≤D)
    (r : ℕ → ℝ) (K : ℕ → ℕ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i≤1)
    (hK : ∀ i<d, levelRow (s+i) m ≤ K (p+i))
    (hR : ∀ i<d, rho (levelTilt (s+i) z) ≤ r (p+i))
    (f : (ℕ → ℕ) → ℝ) (hf : CoordMono f) :
    jointExpect D m m 0 z (fun l => f (windowExcess m s p d l)) ≤
      clipJoint (p+d) r K f := by
  let F := fun e => f (pad p e)
  have hF : CoordMono F := by
    intro e e' he
    apply hf
    intro i
    unfold pad
    split_ifs
    · exact le_rfl
    · exact he _
  have h := actual_block_truncated_le s d (D-(s+d)) m m z le_rfl hz
    (fun i => r (p+i)) (fun i => K (p+i)) (fun i => hr (p+i)) hK hR F hF
  rw [show s+d+(D-(s+d))=D by omega,actualExcessJoint_eq] at h
  have h' := truncated_joint_le_clipped d (fun i => r (p+i)) (fun i => K (p+i))
    (fun i => hr (p+i)) (fun i => hr1 (p+i)) F hF
  exact h.trans (h'.trans (pad_clip_le p d r K hr hr1 f hf))

open Finset
open scoped BigOperators

lemma score_nonneg (n : ℕ) (c : ℕ → ℝ) (x : ℝ) (hx : 0≤x)
    (hc : ∀ i, 0≤c i) (e : ℕ → ℕ) : 0≤score n c x e := by
  unfold score
  exact add_nonneg hx (Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (Nat.cast_nonneg _)))

lemma score_mono (n : ℕ) (c : ℕ → ℝ) (x : ℝ)
    (hc : ∀ i, 0≤c i) (e e' : ℕ → ℕ) (he : ∀ i, e i≤e' i) :
    score n c x e ≤ score n c x e' := by
  unfold score
  apply add_le_add_right
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast he i) (hc i))

theorem source_window_score_le (D m s p d : ℕ) (z : ℝ)
    (hz : 0<z) (hD : s+d≤D)
    (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ) (x : ℝ)
    (hx : 0≤x) (hc : ∀ i, 0≤c i)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i≤1)
    (hK : ∀ i<d, levelRow (s+i) m ≤ K (p+i))
    (hR : ∀ i<d, rho (levelTilt (s+i) z) ≤ r (p+i))
    (f : ℝ → ℝ) (hf : ∀ a b, 0≤a → a≤b → f a≤f b) :
    jointExpect D m m 0 z
      (fun l => f (score (p+d) c x (windowExcess m s p d l))) ≤
      affineEval (p+d) r K c x f := by
  rw [affineEval_eq]
  exact source_window_clipped_le D m s p d z hz hD r K hr hr1 hK hR
    (fun e => f (score (p+d) c x e)) (by
      intro e e' he
      exact hf _ _ (score_nonneg _ _ _ hx hc e) (score_mono _ _ _ hc e e' he))

#print axioms actual_block_truncated_le
#print axioms pad_clip_le
#print axioms source_window_score_le

end
end Swarm.BBFM7.SourceDeficitWindow
