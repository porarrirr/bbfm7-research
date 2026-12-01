import Swarm.Contributions.BBFM7JointSourceFourier
import Swarm.Contributions.BBFM7LiteralDyadicPaths

/-!
Exact finite prefix transport for the literal conditional source law.
The terminal continuation is kept, including its complete normalizer.
The test function is arbitrary, not necessarily positive or monotone.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.LiteralJointPrefix
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss

noncomputable section

def cutLag (d : ℕ) (l : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < d then l i else 0

theorem cut_zero (l : ℕ → ℕ) : cutLag 0 l = fun _ => 0 := by
  funext i
  simp [cutLag]

theorem cut_cons (d j : ℕ) (l : ℕ → ℕ) :
    cutLag (d+1) (consLag j l) = consLag j (cutLag d l) := by
  funext i
  cases i with
  | zero => simp [cutLag, consLag]
  | succ i => simp [cutLag, consLag, Nat.succ_lt_succ_iff]

/-- Raw tilted prefix payoff; at the cut, the actual remaining partition
function appears, not an artificially independent suffix. -/
def prefixPay (r : ℕ → ℝ) (t : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, m, a, w, f => LiteralDyadicPaths.mass r t m a w * f (fun _ => 0)
  | d+1, m, a, w, f =>
      ∑ j ∈ range (a+1), r w^(m-j) *
        prefixPay r t d (m/2) (j/2) (2*w)
          (fun l => f (consLag (m-j) l))

lemma base_pos (z : ℝ) (hz : 0 ≤ z) (d m w : ℕ) :
    0 < LiteralDyadicPaths.baseMass z d m w := by
  induction d generalizing m w with
  | zero => norm_num [LiteralDyadicPaths.baseMass]
  | succ d ih =>
    rw [LiteralDyadicPaths.baseMass]
    exact mul_pos (by positivity) (ih (m/2) (2*w))

lemma square_stride (z : ℝ) (w : ℕ) : (z^w)^2 = z^(2*w) := by
  rw [← pow_mul, Nat.mul_comm w 2]

/-- Evaluation of the exact prefix at its dyadic tilt; the baseline is
independent of the cutoff a. -/
theorem scaled_prefix_mass (z : ℝ) (hz : 0 ≤ z) (d m a w : ℕ)
    (hm : m < 2^d) (ha : a ≤ m) :
    SourcePathKernel.mass (z^w) (prefixNumerator m a) =
      LiteralDyadicPaths.baseMass z d m w *
        LiteralDyadicPaths.mass (LiteralDyadicPaths.tiltRatio z) d m a w := by
  have he : SourcePathKernel.mass (z^w) (prefixNumerator m a) =
      LiteralDyadicPaths.evalR z ((prefixNumerator m a).comp (X^w)) := by
    change (prefixNumerator m a).eval₂ (Int.castRingHom ℝ) (z^w) =
      ((prefixNumerator m a).comp (X^w)).eval₂ (Int.castRingHom ℝ) z
    rw [Polynomial.eval₂_comp', Polynomial.eval₂_pow', Polynomial.eval₂_X]
  rw [he, LiteralDyadicPaths.eval_source_prefix z hz d m a w hm ha]

lemma literal_local_factor (z : ℝ) (hz : 0 ≤ z) (m j w : ℕ)
    (hj : j ≤ m) :
    (1+z^w)^(2*j)*(1+z^(2*w))^(m-j) =
      (1+z^w)^(2*m)*(LiteralDyadicPaths.tiltRatio z w)^(m-j) := by
  let A : ℝ := 1+z^w
  let B : ℝ := 1+z^(2*w)
  have hA : A ≠ 0 := by dsimp [A]; positivity
  change A^(2*j)*B^(m-j) = A^(2*m)*(B/A^2)^(m-j)
  rw [show 2*m=2*j+2*(m-j) by omega, pow_add A, div_pow, pow_mul A 2 (m-j)]
  have hD : (A^2)^(m-j) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hA)
  field_simp [hA, hD]

/-- Telescope *all* child normalizers. This relates the actual jointExpect
to a raw finite weighted prefix with the literal terminal completion.
The depth d is the observed prefix; t is the unobserved remaining depth. -/
theorem joint_prefix_cross (d t m a w : ℕ)
    (hm : m < 2^(d+t)) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    SourcePathKernel.mass (z^w) (prefixNumerator m a) *
      jointExpect (d+t) m a 0 (z^w) (fun l => f (cutLag d l)) =
    LiteralDyadicPaths.baseMass z (d+t) m w *
      prefixPay (LiteralDyadicPaths.tiltRatio z) t d m a w f := by
  induction d generalizing m a w f with
  | zero =>
    simp only [Nat.zero_add, cut_zero, prefixPay]
    rw [joint_const t m a 0 ha (z^w) (pow_nonneg hz _) (f (fun _ => 0)),
      scaled_prefix_mass z hz t m a w (by simpa using hm) ha]
    ring
  | succ d ih =>
    have hdt : d+1+t=d+t+1 := by omega
    have hh : m/2 < 2^(d+t) := by rw [hdt, pow_succ] at hm; omega
    have hden := mass_prefix_positive m a ha (z^w) (pow_nonneg hz w)
    rw [hdt, jointExpect, conditional]
    unfold weighted
    simp only [Nat.sub_zero, mul_one]
    rw [excess_total_source m a ha (z^w)]
    calc
      _ = ∑ e ∈ range (a+1), excessWeight m a 0 (z^w) e *
          jointExpect (d+t) (m/2) ((m-(m-a+e))/2) 0 ((z^w)^2)
            (fun l => f (cutLag (d+1) (consLag (m-a+e) l))) := by
              field_simp [hden.ne']
      _ = LiteralDyadicPaths.baseMass z (d+t+1) m w *
          ∑ e ∈ range (a+1), (LiteralDyadicPaths.tiltRatio z w)^(m-(a-e)) *
            prefixPay (LiteralDyadicPaths.tiltRatio z) t d (m/2) ((a-e)/2)
              (2*w) (fun l => f (consLag (m-(a-e)) l)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro e he
        have hea : e ≤ a := by have := mem_range.mp he; omega
        have hj : a-e ≤ m := by omega
        have hl : m-a+e=m-(a-e) := by omega
        have hlag : m-(m-(a-e))=a-e := by omega
        have hc := ih (m/2) ((a-e)/2) (2*w) hh (by omega)
          (fun l => f (consLag (m-(a-e)) l))
        simp only [excessWeight, Nat.sub_zero, ite_eq_left hea]
        rw [hl, hlag, mass_block m (a-e) hj, square_stride z w]
        simp only [cut_cons]
        calc
          _ = ((1+z^w)^(2*(a-e))*(1+z^(2*w))^(m-(a-e))) *
              (SourcePathKernel.mass (z^(2*w)) (prefixNumerator (m/2) ((a-e)/2)) *
                jointExpect (d+t) (m/2) ((a-e)/2) 0 (z^(2*w))
                  (fun l => f (consLag (m-(a-e)) (cutLag d l)))) := by ring
          _ = _ := by
            rw [hc, literal_local_factor z hz m (a-e) w hj,
              LiteralDyadicPaths.baseMass]
            ring
      _ = _ := by
        rw [prefixPay]
        congr 1
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect
            (fun j => (LiteralDyadicPaths.tiltRatio z w)^(m-j) *
              prefixPay (LiteralDyadicPaths.tiltRatio z) t d (m/2) (j/2)
                (2*w) (fun l => f (consLag (m-j) l))) (a+1))

/-- Cancel the common positive baseline. No expectation, moment, or
weight comparison hypothesis is needed. -/
theorem joint_prefix_raw (d t m a w : ℕ)
    (hm : m < 2^(d+t)) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    LiteralDyadicPaths.mass (LiteralDyadicPaths.tiltRatio z) (d+t) m a w *
      jointExpect (d+t) m a 0 (z^w) (fun l => f (cutLag d l)) =
      prefixPay (LiteralDyadicPaths.tiltRatio z) t d m a w f := by
  have hc := joint_prefix_cross d t m a w hm ha z hz f
  rw [scaled_prefix_mass z hz (d+t) m a w hm ha] at hc
  apply mul_left_cancel₀ (base_pos z hz (d+t) m w).ne'
  calc
    _ = _ := by rw [← mul_assoc]
    _ = _ := hc

theorem raw_mass_positive (d m a w : ℕ) (hm : m<2^d) (ha : a≤m)
    (z : ℝ) (hz : 0≤z) :
    0 < LiteralDyadicPaths.mass (LiteralDyadicPaths.tiltRatio z) d m a w := by
  have h := mass_prefix_positive m a ha (z^w) (pow_nonneg hz w)
  rw [scaled_prefix_mass z hz d m a w hm ha] at h
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (base_pos z hz d m w).le hn)) h

theorem joint_prefix_normalized (d t m a w : ℕ)
    (hm : m < 2^(d+t)) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    jointExpect (d+t) m a 0 (z^w) (fun l => f (cutLag d l)) =
      prefixPay (LiteralDyadicPaths.tiltRatio z) t d m a w f /
        LiteralDyadicPaths.mass (LiteralDyadicPaths.tiltRatio z) (d+t) m a w := by
  apply (eq_div_iff (raw_mass_positive (d+t) m a w hm ha z hz).ne').2
  rw [mul_comm]
  exact joint_prefix_raw d t m a w hm ha z hz f

end

#print axioms joint_prefix_cross
#print axioms joint_prefix_raw
#print axioms joint_prefix_normalized
end Swarm.BBFM7.LiteralJointPrefix
