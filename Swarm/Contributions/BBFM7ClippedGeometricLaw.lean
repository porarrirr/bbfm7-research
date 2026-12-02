import Swarm.Contributions.BBFM7ExactExcessDecoder
import Swarm.Contributions.BBFM7DirectedScalarReplay

/-! The two comparison distributions in #423 and #422 are different.
Transfer increasing payoffs from normalized truncated geometrics to the
clipped infinite geometric, then identify the exact finite moments with
DirectedExp.clippedMean and clippedSecond. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ClippedGeometricLaw

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open DirectedExp

noncomputable section

def clipWeight (r : ℝ) (K i : ℕ) : ℝ :=
  (if i < K then 1-r else 1)*r^i

def clipExpect (r : ℝ) (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  weighted (clipWeight r K) f (K+1)

lemma clipWeight_nonneg (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (K i : ℕ) :
    0 ≤ clipWeight r K i := by
  unfold clipWeight
  apply mul_nonneg _ (pow_nonneg hr i)
  split_ifs
  · linarith
  · norm_num

lemma clipExpect_zero (r : ℝ) (f : ℕ → ℝ) : clipExpect r 0 f = f 0 := by
  simp [clipExpect, weighted, clipWeight]

lemma clipWeight_succ (r : ℝ) (K i : ℕ) :
    clipWeight r (K+1) (i+1) = r*clipWeight r K i := by
  unfold clipWeight
  simp only [Nat.add_lt_add_iff_right, pow_succ]
  ring

theorem clipExpect_succ (r : ℝ) (K : ℕ) (f : ℕ → ℝ) :
    clipExpect r (K+1) f =
      (1-r)*f 0+r*clipExpect r K (fun i => f (i+1)) := by
  unfold clipExpect weighted
  rw [Finset.sum_range_succ' (fun i => clipWeight r (K+1) i*f i) (K+1)]
  have h0 : clipWeight r (K+1) 0 = 1-r := by simp [clipWeight]
  rw [h0, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [clipWeight_succ]
  ring

theorem clip_const (r : ℝ) (K : ℕ) (C : ℝ) :
    clipExpect r K (fun _ => C) = C := by
  induction K with
  | zero => exact clipExpect_zero r _
  | succ K ih =>
    rw [clipExpect_succ, ih]
    ring

theorem clip_linear (r : ℝ) (K : ℕ) (f g : ℕ → ℝ) (A B C : ℝ) :
    clipExpect r K (fun i => A*f i+B*g i+C) =
      A*clipExpect r K f+B*clipExpect r K g+C := by
  unfold clipExpect
  simp only [weighted_add, weighted_scale]
  change A*weighted (clipWeight r K) f (K+1)+
    B*weighted (clipWeight r K) g (K+1)+clipExpect r K (fun _ => C) = _
  rw [clip_const]

theorem clip_mono (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) :
    clipExpect r K f ≤ clipExpect r K g := by
  unfold clipExpect weighted
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (clipWeight_nonneg r hr hr1 K i))

/-- Likelihood-ratio ordering: the last bin absorbs the whole
remaining geometric tail. In particular the two laws are not identified. -/
theorem truncated_le_clipped (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (_hr1 : r ≤ 1)
    (f : ℕ → ℝ) (hf : Monotone f) :
    geomExpect r K f ≤ clipExpect r K f := by
  have hfac (i j : ℕ) (hij : i ≤ j) :
      (if i < K then 1-r else 1:ℝ) ≤ (if j < K then 1-r else 1:ℝ) := by
    by_cases hj : j < K
    · have hi := hij.trans_lt hj
      simp only [ite_eq_left hi, ite_eq_left hj, le_refl]
    · by_cases hi : i < K
      · simp only [ite_eq_left hi, ite_eq_right hj]
        linarith only [hr, _hr1]
      · simp only [ite_eq_right hi, ite_eq_right hj, le_refl]
  have hc (i j : ℕ) (hij : i ≤ j) :
      r^j*clipWeight r K i ≤ r^i*clipWeight r K j := by
    unfold clipWeight
    calc
      _ = (r^i*r^j)*(if i < K then 1-r else 1) := by ring
      _ ≤ (r^i*r^j)*(if j < K then 1-r else 1) :=
        mul_le_mul_of_nonneg_left (hfac i j hij) (by positivity)
      _ = _ := by ring
  have hh := weighted_lr_compare (K+1) (fun i => r^i) (clipWeight r K) f hc hf
  have hn : weighted (clipWeight r K) (fun _ => 1) (K+1) = 1 :=
    clip_const r K 1
  rw [hn, mul_one] at hh
  unfold geomExpect clipExpect
  exact (div_le_iff₀ (geom_normalizer_pos r K hr)).2 hh

lemma clippedMean_shift (r : ℝ) (K : ℕ) :
    clippedMean r (K+1) = r*(1+clippedMean r K) := by
  induction K with
  | zero => simp [clippedMean]
  | succ K ih =>
    have hK : clippedMean r (K+1) = clippedMean r K+r^(K+1) := rfl
    calc
      clippedMean r (K+1+1) =
          clippedMean r (K+1)+r^(K+1+1) := rfl
      _ = r*(1+clippedMean r K)+r^(K+1+1) := by rw [ih]
      _ = r*(1+clippedMean r (K+1)) := by
        rw [hK, pow_succ r (K+1)]
        ring

lemma clippedSecond_shift (r : ℝ) (K : ℕ) :
    clippedSecond r (K+1) = r*(1+2*clippedMean r K+clippedSecond r K) := by
  induction K with
  | zero => simp [clippedSecond, clippedMean]
  | succ K ih =>
    have hM : clippedMean r (K+1) = clippedMean r K+r^(K+1) := rfl
    have hS : clippedSecond r (K+1) =
        clippedSecond r K+(2*(K:ℝ)+1)*r^(K+1) := rfl
    calc
      clippedSecond r (K+1+1) =
          clippedSecond r (K+1)+(2*((K+1:ℕ):ℝ)+1)*r^(K+1+1) := rfl
      _ = r*(1+2*clippedMean r K+clippedSecond r K)+
          (2*((K+1:ℕ):ℝ)+1)*r^(K+1+1) := by rw [ih]
      _ = r*(1+2*clippedMean r (K+1)+clippedSecond r (K+1)) := by
        rw [hM, hS, pow_succ r (K+1)]
        push_cast
        ring

/-- The executable first moment in #422 is the exact mean of the
clipped comparison law, not the mean of a normalized finite truncation. -/
theorem clip_first (r : ℝ) (K : ℕ) :
    clipExpect r K (fun i => (i:ℝ)) = clippedMean r K := by
  induction K with
  | zero => rw [clipExpect_zero, clippedMean]; norm_num
  | succ K ih =>
    rw [clipExpect_succ, clippedMean_shift]
    have hfun : (fun i : ℕ => ((i+1:ℕ):ℝ)) =
        (fun i : ℕ => 1*(i:ℝ)+0*(0:ℝ)+1) := by
      funext i
      push_cast
      ring
    rw [hfun, clip_linear, ih]
    ring

theorem clip_second (r : ℝ) (K : ℕ) :
    clipExpect r K (fun i => (i:ℝ)^2) = clippedSecond r K := by
  induction K with
  | zero => rw [clipExpect_zero, clippedSecond]; norm_num
  | succ K ih =>
    rw [clipExpect_succ, clippedSecond_shift]
    have hfun : (fun i : ℕ => ((i+1:ℕ):ℝ)^2) =
        (fun i : ℕ => 1*(i:ℝ)^2+2*(i:ℝ)+1) := by
      funext i
      push_cast
      ring
    rw [hfun, clip_linear, ih, clip_first]
    ring

def clipJoint : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → ((ℕ → ℕ) → ℝ) → ℝ
  | 0, _, _, f => f (fun _ => 0)
  | d+1, r, K, f =>
      clipExpect (r 0) (K 0) (fun e =>
        clipJoint d (fun i => r (i+1)) (fun i => K (i+1))
          (fun t => f (consLag e t)))

theorem clipJoint_mono (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (f g : (ℕ → ℕ) → ℝ) (h : ∀ l, f l ≤ g l) :
    clipJoint d r K f ≤ clipJoint d r K g := by
  induction d generalizing r K f g with
  | zero => exact h _
  | succ d ih =>
    simp only [clipJoint]
    apply clip_mono _ _ (hr 0) (hr1 0)
    intro e
    exact ih _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1)) _ _
      (fun t => h (consLag e t))

theorem clipJoint_const (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (C : ℝ) :
    clipJoint d r K (fun _ => C) = C := by
  induction d generalizing r K with
  | zero => rfl
  | succ d ih =>
    simp only [clipJoint, ih, clip_const]

theorem clipJoint_linear (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (f g : (ℕ → ℕ) → ℝ) (A B C : ℝ) :
    clipJoint d r K (fun l => A*f l+B*g l+C) =
      A*clipJoint d r K f+B*clipJoint d r K g+C := by
  induction d generalizing r K f g with
  | zero => rfl
  | succ d ih =>
    simp only [clipJoint, ih, clip_linear]

/-- Product comparison of increasing payoffs, obtained by backwards
induction, with no independence claim about the actual lags. -/
theorem truncated_joint_le_clipped (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (f : (ℕ → ℕ) → ℝ) (hf : CoordMono f) :
    geomJoint d r K f ≤ clipJoint d r K f := by
  induction d generalizing r K f with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [geomJoint, clipJoint]
    let G : ℕ → ℝ := fun e => clipJoint d (fun i => r (i+1))
      (fun i => K (i+1)) (fun t => f (consLag e t))
    have hm : Monotone G := by
      intro e e' he
      apply clipJoint_mono _ _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1))
      intro t
      exact hf _ _ (cons_mono he (fun _ => le_rfl))
    have h := geom_mono (r 0) (K 0) (hr 0) _
      G (fun e => ih _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1)) _
        (fun t t' ht => hf _ _ (cons_mono le_rfl ht)))
    exact h.trans (truncated_le_clipped (r 0) (K 0) (hr 0) (hr1 0) G hm)

/-- Direct semantic connection from the actual source law and the exact
decoder of #423 to the finite clipped-product law of #422. -/
theorem actual_decoded_clipped_le (d m : ℕ) (z : ℝ)
    (r : ℕ → ℝ) (K : ℕ → ℕ) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hK : ∀ i < d, levelRow i m ≤ K i)
    (hR : ∀ i < d, rho (levelTilt i z) ≤ r i)
    (f : (ℕ → ℕ) → ℝ) (hf : CoordMono f) :
    jointExpect d m m 0 z f ≤
      clipJoint d r K (fun e => f (ExcessDecoder.decode d m m e)) := by
  have h := ExcessDecoder.actual_lag_product_le d m z r K hz hr hK hR f hf
  exact h.trans (truncated_joint_le_clipped d r K hr hr1 _
    (fun e e' he => hf _ _ (ExcessDecoder.decode_mono d m m m e e' le_rfl he)))

/-- An affine score and its exact first two moments. Recursion matches
the independent geometric-product comparison; no external moment table. -/
def affineEval : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → (ℕ → ℝ) →
    ℝ → (ℝ → ℝ) → ℝ
  | 0, _, _, _, x, f => f x
  | d+1, r, K, c, x, f =>
      clipExpect (r 0) (K 0) (fun e =>
        affineEval d (fun i => r (i+1)) (fun i => K (i+1))
          (fun i => c (i+1)) (x+c 0*(e:ℝ)) f)

def score (d : ℕ) (c : ℕ → ℝ) (x : ℝ) (e : ℕ → ℕ) : ℝ :=
  x+∑ i ∈ range d, c i*(e i:ℝ)

theorem affineEval_eq (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (c : ℕ → ℝ) (x : ℝ) (f : ℝ → ℝ) :
    affineEval d r K c x f = clipJoint d r K (fun e => f (score d c x e)) := by
  induction d generalizing r K c x with
  | zero => simp [affineEval, clipJoint, score]
  | succ d ih =>
    simp only [affineEval, clipJoint]
    apply congrArg (clipExpect (r 0) (K 0))
    funext e
    rw [ih]
    apply congrArg (clipJoint d (fun i => r (i+1)) (fun i => K (i+1)))
    funext t
    congr 1
    unfold score
    rw [Finset.sum_range_succ']
    simp only [consLag]
    ring

def totalMean : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | d+1, r, K, c => c 0*clippedMean (r 0) (K 0)+
      totalMean d (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))

def totalVar : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | d+1, r, K, c =>
      c 0^2*(clippedSecond (r 0) (K 0)-clippedMean (r 0) (K 0)^2)+
      totalVar d (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))

theorem affine_first (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ) (x : ℝ) :
    affineEval d r K c x id = x+totalMean d r K c := by
  induction d generalizing r K c x with
  | zero => simp [affineEval, totalMean]
  | succ d ih =>
    simp only [affineEval, totalMean, ih]
    let M := totalMean d (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))
    change clipExpect (r 0) (K 0) (fun e => x+c 0*(e:ℝ)+M) = _
    have he : (fun e : ℕ => x+c 0*(e:ℝ)+M) =
        (fun e : ℕ => c 0*(e:ℝ)+0*(0:ℝ)+(x+M)) := by funext e; ring
    rw [he, clip_linear, clip_first]
    dsimp [M]
    ring

theorem affine_shifted_second (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (c : ℕ → ℝ) (x S : ℝ) :
    affineEval d r K c x (fun t => (t-S)^2) =
      (x+totalMean d r K c-S)^2+totalVar d r K c := by
  induction d generalizing r K c x with
  | zero => simp [affineEval, totalMean, totalVar]
  | succ d ih =>
    simp only [affineEval, totalMean, totalVar, ih]
    let M := totalMean d (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))
    let V := totalVar d (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))
    change clipExpect (r 0) (K 0) (fun e => (x+c 0*(e:ℝ)+M-S)^2+V) = _
    have he : (fun e : ℕ => (x+c 0*(e:ℝ)+M-S)^2+V) =
        (fun e : ℕ => c 0^2*(e:ℝ)^2+2*c 0*(x+M-S)*(e:ℝ)+
          ((x+M-S)^2+V)) := by funext e; ring
    rw [he, clip_linear, clip_first, clip_second]
    dsimp [M, V]
    ring

#print axioms actual_decoded_clipped_le
#print axioms clip_first
#print axioms clip_second
#print axioms affine_shifted_second

end
end Swarm.BBFM7.ClippedGeometricLaw
