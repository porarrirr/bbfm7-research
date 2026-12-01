import Swarm.Contributions.BBFM7TruncatedGeometricComparison
import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Direct carry-adjoint comparison for an arbitrary nonnegative score on the
actual finite dyadic law. The clipped-law comparison below is reused from
#428/#430; no unverified decoder or directed small-tilt evaluator is imported.
The mean completion is finite and does not use an infinite probability space. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ModerateCarry

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison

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
        linarith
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


def infMean (r : ℝ) : ℝ := r/(1-r)
def infVar (r : ℝ) : ℝ := r/(1-r)^2
def missing (r : ℝ) (K : ℕ) : ℝ := r^(K+1)/(1-r)
def cmean (r : ℝ) (K : ℕ) : ℝ := clipExpect r K (fun i => (i:ℝ))
def csecond (r : ℝ) (K : ℕ) : ℝ := clipExpect r K (fun i => (i:ℝ)^2)

lemma cmean_succ (r : ℝ) (K : ℕ) :
    cmean r (K+1) = r*(1+cmean r K) := by
  unfold cmean
  rw [clipExpect_succ]
  have h : (fun i : ℕ => ((i+1:ℕ):ℝ)) =
      (fun i : ℕ => 1*(i:ℝ)+0*(i:ℝ)+1) := by
    funext i; push_cast; ring
  rw [h,clip_linear]
  ring

lemma csecond_succ (r : ℝ) (K : ℕ) :
    csecond r (K+1) = r*(1+2*cmean r K+csecond r K) := by
  unfold csecond cmean
  rw [clipExpect_succ]
  have h : (fun i : ℕ => ((i+1:ℕ):ℝ)^2) =
      (fun i : ℕ => 1*(i:ℝ)^2+2*(i:ℝ)+1) := by
    funext i; push_cast; ring
  rw [h,clip_linear]
  ring

lemma cmean_closed (r : ℝ) (K : ℕ) (hr : r < 1) :
    cmean r K = infMean r - missing r K := by
  have hn : 1-r ≠ 0 := by linarith
  induction K with
  | zero => simp [cmean,clipExpect_zero,infMean,missing]
  | succ K ih =>
    rw [cmean_succ,ih]
    unfold infMean missing
    rw [pow_succ]
    field_simp [hn]
    ring

lemma csecond_closed (r : ℝ) (K : ℕ) (hr : r < 1) :
    csecond r K = r*(1+r)/(1-r)^2 -
      r^(K+1)*(2*(K:ℝ)*(1-r)+1+r)/(1-r)^2 := by
  have hn : 1-r ≠ 0 := by linarith
  induction K with
  | zero =>
    rw [csecond,clipExpect_zero]
    norm_num
  | succ K ih =>
    rw [csecond_succ, cmean_closed r K hr, ih]
    unfold infMean missing
    push_cast
    rw [pow_succ]
    field_simp [hn]
    ring

lemma variance_gap (r : ℝ) (K : ℕ) (hr : r < 1) :
    infVar r-(csecond r K-cmean r K^2) =
      r^(K+1)*((2*(K:ℝ)+1)*(1-r)+r^(K+1))/(1-r)^2 := by
  rw [csecond_closed r K hr,cmean_closed r K hr]
  unfold infMean infVar missing
  field_simp [show 1-r≠0 by linarith]
  ring

lemma variance_le (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r < 1) :
    csecond r K-cmean r K^2 ≤ infVar r := by
  have h := variance_gap r K hr1
  have hp : 0 ≤ r^(K+1)*((2*(K:ℝ)+1)*(1-r)+r^(K+1))/(1-r)^2 :=
    div_nonneg (mul_nonneg (pow_nonneg hr _) (add_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr hr1.le)) (pow_nonneg hr _))) (sq_nonneg _)
  linarith only [h,hp]

/-- Translation to the exact unbounded geometric mean. Its variance is
still the finite clipped variance; the translation increases every
coordinate, so every increasing payoff remains a valid upper bound. -/
def completed (r : ℝ) (K : ℕ) (f : ℝ → ℝ) : ℝ :=
  clipExpect r K (fun e => f ((e:ℝ)+missing r K))

lemma completed_mono (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r < 1)
    (f g : ℝ → ℝ) (h : ∀ x, f x ≤ g x) :
    completed r K f ≤ completed r K g :=
  clip_mono r K hr hr1.le _ _ (fun e => h ((e:ℝ)+missing r K))

lemma completed_const (r : ℝ) (K : ℕ) (C : ℝ) :
    completed r K (fun _ => C) = C := clip_const r K C

lemma completed_linear (r : ℝ) (K : ℕ) (f g : ℝ → ℝ) (A B C : ℝ) :
    completed r K (fun x => A*f x+B*g x+C) =
      A*completed r K f+B*completed r K g+C := by
  unfold completed
  exact clip_linear r K _ _ A B C

lemma truncated_le_completed (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r < 1)
    (f : ℝ → ℝ) (hf : Monotone f) :
    geomExpect r K (fun i => f (i:ℝ)) ≤ completed r K f := by
  have h := truncated_le_clipped r K hr hr1.le
    (fun i => f (i:ℝ)) (fun i j hij => hf (by exact_mod_cast hij))
  have hd : 0 ≤ missing r K :=
    div_nonneg (pow_nonneg hr _) (sub_nonneg.mpr hr1.le)
  exact h.trans (clip_mono r K hr hr1.le _ _ (fun i => hf (by linarith)))

lemma completed_mean (r : ℝ) (K : ℕ) (hr1 : r < 1) :
    completed r K id = infMean r := by
  unfold completed
  have h : (fun e : ℕ => id ((e:ℝ)+missing r K)) =
      (fun e : ℕ => 1*(e:ℝ)+0*(e:ℝ)+missing r K) := by
    funext e; simp
  rw [h,clip_linear]
  change 1*cmean r K+0*cmean r K+missing r K = _
  rw [cmean_closed r K hr1]
  ring

lemma completed_square (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r < 1)
    (x c S : ℝ) :
    completed r K (fun e => (x+c*e-S)^2) ≤
      (x+c*infMean r-S)^2+c^2*infVar r := by
  unfold completed
  have h : (fun e : ℕ => (x+c*((e:ℝ)+missing r K)-S)^2) =
      (fun e : ℕ => c^2*(e:ℝ)^2+
        (2*c*(x+c*missing r K-S))*(e:ℝ)+(x+c*missing r K-S)^2) := by
    funext e; ring
  rw [h,clip_linear]
  change c^2*csecond r K+2*c*(x+c*missing r K-S)*cmean r K+
    (x+c*missing r K-S)^2 ≤ _
  calc
    _ = (x+c*(cmean r K+missing r K)-S)^2+
        c^2*(csecond r K-cmean r K^2) := by ring
    _ ≤ (x+c*infMean r-S)^2+c^2*infVar r := by
      have hm : cmean r K+missing r K=infMean r := by
        rw [cmean_closed r K hr1]; ring
      rw [hm]
      have hv := mul_le_mul_of_nonneg_left
        (variance_le r K hr hr1) (sq_nonneg c)
      nlinarith only [hv]

/-- All comparison increments are integrated separately, with the
actual finite caps. This is NOT the source probability law. -/
def eval : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → (ℕ → ℝ) → ℝ → (ℝ → ℝ) → ℝ
  | 0, _, _, _, x, f => f x
  | d+1, r, K, c, x, f => completed (r 0) (K 0) (fun e =>
      eval d (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))
        (x+c 0*e) f)

lemma eval_mono (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (x y : ℝ) (f g : ℝ → ℝ) (h : ∀ t, f (x+t) ≤ g (y+t)) :
    eval d r K c x f ≤ eval d r K c y g := by
  induction d generalizing r K c x y with
  | zero =>
    simpa [eval] using h 0
  | succ d ih =>
    simp only [eval]
    apply completed_mono _ _ (hr 0) (hr1 0)
    intro e
    apply ih _ _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1))
    intro t
    simpa only [add_assoc] using h (c 0*e+t)

lemma eval_mono_x (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (x y : ℝ) (hxy : x ≤ y) (f : ℝ → ℝ) (hf : Monotone f) :
    eval d r K c x f ≤ eval d r K c y f :=
  eval_mono d r K c hr hr1 x y f f (fun t => hf (add_le_add_left hxy t))

lemma eval_linear (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (x A B C : ℝ) (f g : ℝ → ℝ) :
    eval d r K c x (fun t => A*f t+B*g t+C) =
      A*eval d r K c x f+B*eval d r K c x g+C := by
  induction d generalizing r K c x with
  | zero => rfl
  | succ d ih =>
    simp only [eval,ih,completed_linear]

def totalMean : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, r, c => c 0*infMean (r 0)+
      totalMean d (fun i => r (i+1)) (fun i => c (i+1))
def totalVar : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, r, c => c 0^2*infVar (r 0)+
      totalVar d (fun i => r (i+1)) (fun i => c (i+1))

lemma eval_first (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (x : ℝ) (hr1 : ∀ i, r i<1) :
    eval d r K c x id=x+totalMean d r c := by
  induction d generalizing r K c x with
  | zero => simp [eval,totalMean]
  | succ d ih =>
    simp only [eval,totalMean]
    let M := totalMean d (fun i => r (i+1)) (fun i => c (i+1))
    have he : (fun e : ℝ => eval d (fun i => r (i+1)) (fun i => K (i+1))
        (fun i => c (i+1)) (x+c 0*e) id) =
        (fun e : ℝ => c 0*id e+0*id e+(x+M)) := by
      funext e
      rw [ih _ _ _ _ (fun i => hr1 (i+1))]
      dsimp [M]; ring
    rw [he,completed_linear,completed_mean _ _ (hr1 0)]
    dsimp [M]; ring

lemma eval_shifted_second (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (x S : ℝ) (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1) :
    eval d r K c x (fun t => (t-S)^2) ≤
      (x+totalMean d r c-S)^2+totalVar d r c := by
  induction d generalizing r K c x with
  | zero => simp [eval,totalMean,totalVar]
  | succ d ih =>
    let M := totalMean d (fun i => r (i+1)) (fun i => c (i+1))
    let V := totalVar d (fun i => r (i+1)) (fun i => c (i+1))
    simp only [eval,totalMean,totalVar]
    have h := completed_mono (r 0) (K 0) (hr 0) (hr1 0)
      (fun e => eval d (fun i => r (i+1)) (fun i => K (i+1))
        (fun i => c (i+1)) (x+c 0*e) (fun t => (t-S)^2))
      (fun e => (x+c 0*e+M-S)^2+V)
      (fun e => ih _ _ _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1)))
    have hfun : (fun e : ℝ => (x+c 0*e+M-S)^2+V) =
        (fun e : ℝ => 1*((x+M)+c 0*e-S)^2+0*id e+V) := by
      funext e; ring
    rw [hfun,completed_linear] at h
    have hh := completed_square (r 0) (K 0) (hr 0) (hr1 0) (x+M) (c 0) S
    dsimp [M,V] at h hh
    linarith only [h,hh,show
      (x+totalMean d (fun i => r (i+1)) (fun i => c (i+1))+
        c 0*infMean (r 0)-S)^2 =
      (x+(c 0*infMean (r 0)+totalMean d (fun i => r (i+1))
        (fun i => c (i+1)))-S)^2 by ring]

/-- Backward affine adjoint of the carry map L_i <= (L_(i-1)+1)/2+e_i.
All coefficients are the exact finite adjoint, not interval sums. -/
def coeffs : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, _, _ => 0
  | d+1, c, 0 => c 0+coeffs d (fun i => c (i+1)) 0/2
  | d+1, c, i+1 => coeffs d (fun j => c (j+1)) i

def carryBase : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | d+1, c => carryBase d (fun i => c (i+1))+
      coeffs d (fun i => c (i+1)) 0/2

def score : ℕ → (ℕ → ℝ) → (ℕ → ℕ) → ℝ
  | 0, _, _ => 0
  | d+1, c, l => c 0*(l 0:ℝ)+score d (fun i => c (i+1)) (fun i => l (i+1))

lemma coeffs_nonneg (d : ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0≤c i) :
    ∀ i, 0≤coeffs d c i := by
  induction d generalizing c with
  | zero => intro i; exact le_rfl
  | succ d ih =>
    intro i
    cases i with
    | zero =>
      exact add_nonneg (hc 0) (div_nonneg (ih _ (fun j => hc (j+1)) 0) (by norm_num))
    | succ i => exact ih _ (fun j => hc (j+1)) i

lemma score_nonneg (d : ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0≤c i)
    (l : ℕ → ℕ) : 0≤score d c l := by
  induction d generalizing c l with
  | zero => exact le_rfl
  | succ d ih =>
    exact add_nonneg (mul_nonneg (hc 0) (Nat.cast_nonneg _))
      (ih _ (fun i => hc (i+1)) _)

lemma score_sum (d : ℕ) (c : ℕ → ℝ) (l : ℕ → ℕ) :
    score d c l = ∑ i ∈ range d, c i*(l i:ℝ) := by
  induction d generalizing c l with
  | zero => simp [score]
  | succ d ih =>
    rw [score,ih,Finset.sum_range_succ']
    ring

private lemma conditional_mono_support (m a : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0≤z)
    (f g : ℕ → ℝ) (h : ∀ l, m-a≤l → l≤m → f l≤g l) :
    conditional m a 0 z f ≤ conditional m a 0 z g := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (normalizer_pos m a 0 ha z hz).le
  unfold weighted
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (h (m-a+i) (by omega) (by omega))
    (excessWeight_nonneg m a 0 z hz i)

/-- Main source transport. Induct on the actual conditional prefix:
there is no assumed decoder, no independent true lag, and no unproved
stochastic ordering of the full source law. P is an upper predecessor,
with P=-1 at the original root. -/
theorem actual_carry_eval (d m a : ℕ) (z : ℝ) (ha : a≤m) (hz : 0<z)
    (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1) (hc : ∀ i, 0≤c i)
    (hK : ∀ i<d, levelRow i m≤K i)
    (hR : ∀ i<d, rho (levelTilt i z)≤r i)
    (P x : ℝ) (hP : ((m-a:ℕ):ℝ)≤(P+1)/2)
    (f : ℝ → ℝ) (hf : Monotone f) :
    jointExpect d m a 0 z (fun l => f (x+score d c l)) ≤
      eval d r K (coeffs d c) (x+carryBase d c+(P+1)/2*coeffs d c 0) f := by
  induction d generalizing m a z r K c P x with
  | zero => simp [jointExpect,score,eval,coeffs,carryBase]
  | succ d ih =>
    let cs := fun i => c (i+1)
    let C := coeffs (d+1) c 0
    let B := carryBase (d+1) c
    let y := x+B+(P+1)/2*C
    let G : ℝ → ℝ := fun e => eval d (fun i => r (i+1)) (fun i => K (i+1))
      (coeffs d cs) (y+C*e) f
    have hC : 0≤C := coeffs_nonneg _ _ hc 0
    have hG : Monotone G := by
      intro e e' he
      apply eval_mono_x _ _ _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1)) _ _ _ _ hf
      exact add_le_add_right (mul_le_mul_of_nonneg_left he hC) y
    have hcond : conditional m a 0 z (fun l =>
        jointExpect d (m/2) ((m-l)/2) 0 (z^2)
          (fun t => f (x+score (d+1) c (consLag l t)))) ≤
        conditional m a 0 z (fun l => G ((l-(m-a):ℕ):ℝ)) := by
      apply conditional_mono_support m a ha z hz.le
      intro l hlo hhi
      have hnat : 2*(m/2-(m-l)/2)≤l+1 := by omega
      have hcast : 2*((m/2-(m-l)/2:ℕ):ℝ)≤(l:ℝ)+1 := by exact_mod_cast hnat
      have hchild : ((m/2-(m-l)/2:ℕ):ℝ)≤((l:ℝ)+1)/2 := by linarith
      have hh := ih (m/2) ((m-l)/2) (z^2) (by omega) (sq_pos_of_pos hz)
        (fun i => r (i+1)) (fun i => K (i+1)) cs
        (fun i => hr (i+1)) (fun i => hr1 (i+1)) (fun i => hc (i+1))
        (fun i hi => hK (i+1) (by omega)) (fun i hi => hR (i+1) (by omega))
        (l:ℝ) (x+c 0*(l:ℝ)) hchild
      have hfun : (fun t : ℕ→ℕ => f (x+score (d+1) c (consLag l t))) =
          (fun t => f ((x+c 0*(l:ℝ))+score d cs t)) := by
        funext t
        simp only [score,consLag,cs,add_assoc]
      rw [hfun]
      refine hh.trans ?_
      apply eval_mono_x _ _ _ _ (fun i => hr (i+1)) (fun i => hr1 (i+1)) _ _ _ _ hf
      have hl : (l:ℝ)≤(P+1)/2+((l-(m-a):ℕ):ℝ) := by
        rw [Nat.cast_sub hlo]
        linarith only [hP]
      have hp := mul_le_mul_of_nonneg_left hl hC
      dsimp [y,B,C,carryBase,coeffs,cs] at hp ⊢
      linarith only [hp]
    have hg := actual_conditional_excess_le m a 0 (K 0) z (r 0) ha hz
      (by have h := hK 0 (Nat.zero_lt_succ d); change m≤K 0 at h; omega)
      (hR 0 (Nat.zero_lt_succ d)) (fun e => G (e:ℝ))
      (fun i j hij => hG (by exact_mod_cast hij))
    have hc' := truncated_le_completed (r 0) (K 0) (hr 0) (hr1 0) G hG
    change _ ≤ completed (r 0) (K 0) G
    exact hcond.trans (hg.trans hc')

/-- The exact dyadic mean-loss adjoint telescopes: each coefficient uses
just the two logistic endpoints. No sum of independently rounded
differences is needed. -/
theorem coeff_head_telescope (d j : ℕ) (p : ℕ → ℝ) :
    coeffs d (fun i => 2*(2:ℝ)^(j+i)*(p (j+i)-p (j+i+1))) 0 =
      2*(2:ℝ)^j*(p j-p (j+d)) := by
  induction d generalizing j with
  | zero => simp [coeffs]
  | succ d ih =>
    simp only [coeffs]
    have he : (fun i => 2*(2:ℝ)^(j+(i+1))*
        (p (j+(i+1))-p (j+(i+1)+1))) =
        (fun i => 2*(2:ℝ)^(j+1+i)*(p (j+1+i)-p (j+1+i+1))) := by
      funext i
      rw [show j+(i+1)=j+1+i by omega]
    rw [he,ih (j+1)]
    rw [Nat.add_zero, pow_succ, show j+1+d=j+(d+1) by omega]
    ring

/-- A monotone square envelope. The true score is nonnegative, so
we may discard the unfavorable sign only where it is actually needed. -/
def envelope (S y : ℝ) : ℝ := max (S^2) ((max 0 (y-S))^2)
lemma envelope_mono (S : ℝ) : Monotone (envelope S) := by
  intro x y h
  unfold envelope
  apply max_le_max le_rfl
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right h S)) 2

lemma square_le_envelope (S y : ℝ) (_hS : 0≤S) (hy : 0≤y) :
    (y-S)^2≤envelope S y := by
  unfold envelope
  by_cases h : 0≤y-S
  · rw [max_eq_right h]
    exact le_max_right _ _
  · have h' : y≤S := by linarith
    exact (by nlinarith only [mul_nonneg hy (show 0≤2*S-y by linarith)] :
      (y-S)^2≤S^2).trans (le_max_left _ _)

lemma envelope_le_square (S y : ℝ) :
    envelope S y≤S^2+(y-S)^2 := by
  unfold envelope
  apply max_le
  · nlinarith only [sq_nonneg (y-S)]
  · by_cases h : 0≤y-S
    · rw [max_eq_right h]; nlinarith only [sq_nonneg S]
    · rw [max_eq_left (le_of_not_ge h)]
      nlinarith only [sq_nonneg S,sq_nonneg (y-S)]

lemma adverse_quadratic (S y t : ℝ) (ht : 0<t) :
    max 0 (y-S) ≤ (y-S)^2/(4*t)+t/4+(y-S)/2 := by
  have hden : 0<4*t := by positivity
  apply (le_of_mul_le_mul_right _ hden)
  have he : ((y-S)^2/(4*t)+t/4+(y-S)/2)*(4*t)=
      (y-S)^2+t^2+2*t*(y-S) := by field_simp [ht.ne']; ring
  rw [he]
  by_cases h : 0≤y-S
  · rw [max_eq_right h]
    nlinarith only [sq_nonneg (y-S-t)]
  · rw [max_eq_left (le_of_not_ge h)]
    nlinarith only [sq_nonneg (y-S+t)]

/-- Actual joint law, arbitrary explicit coefficient prefix, and
scalar unbounded geometric moments. The two charges are evaluated
against the SAME comparator. No free stochastic moment premise. -/
theorem actual_signed_score_budget (d m : ℕ) (z S : ℝ) (hz : 0<z) (hS : 0≤S)
    (r : ℕ→ℝ) (K : ℕ→ℕ) (c : ℕ→ℝ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1) (hc : ∀ i, 0≤c i)
    (hK : ∀ i<d, levelRow i m≤K i)
    (hR : ∀ i<d, rho (levelTilt i z)≤r i)
    (t : ℝ) (ht : 0<t) :
    let w := coeffs d c
    let M := carryBase d c+totalMean d r w
    let V := totalVar d r w
    jointExpect d m m 0 z (fun l => (score d c l-S)^2) ≤
        S^2+(M-S)^2+V ∧
    jointExpect d m m 0 z (fun l => max 0 (score d c l-S)) ≤
        ((M-S)^2+V)/(4*t)+t/4+(M-S)/2 := by
  dsimp only
  let w := coeffs d c
  let x := carryBase d c
  let M := x+totalMean d r w
  let V := totalVar d r w
  have hP : ((m-m:ℕ):ℝ)≤((-1:ℝ)+1)/2 := by norm_num
  have h1 := actual_carry_eval d m m z le_rfl hz r K c hr hr1 hc hK hR
    (-1) 0 hP (envelope S) (envelope_mono S)
  have h2 := actual_carry_eval d m m z le_rfl hz r K c hr hr1 hc hK hR
    (-1) 0 hP (fun y => max 0 (y-S)) (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h S))
  norm_num at h1 h2
  have hq := eval_shifted_second d r K w x S hr hr1
  have hm := eval_first d r K w x hr1
  constructor
  · have hs := joint_mono d m m 0 le_rfl z hz.le
      (fun l => (score d c l-S)^2) (fun l => envelope S (score d c l))
      (fun l => square_le_envelope S _ hS (score_nonneg d c hc l))
    have he := eval_mono d r K w hr hr1 x x (envelope S)
      (fun y => 1*(y-S)^2+0*y+S^2) (fun y => by
        have h := envelope_le_square S (x+y)
        nlinarith only [h])
    rw [eval_linear] at he
    change _ ≤ S^2+(M-S)^2+V
    dsimp [w,x,M,V] at hs h1 he hq ⊢
    linarith only [hs,h1,he,hq]
  · have he := eval_mono d r K w hr hr1 x x (fun y => max 0 (y-S))
      (fun y => (1/(4*t))*(y-S)^2+(1/2)*id y+(t/4-S/2)) (fun y => by
        have h := adverse_quadratic S (x+y) t ht
        dsimp [id]
        linarith only [h,show (1/(4*t))*(x+y-S)^2=(x+y-S)^2/(4*t) by ring])
    rw [eval_linear] at he
    have hq' := mul_le_mul_of_nonneg_left hq (show 0≤1/(4*t) by positivity)
    change _ ≤ ((M-S)^2+V)/(4*t)+t/4+(M-S)/2
    dsimp [w,x,M,V] at h2 he hm hq' ⊢
    linarith only [h2,he,hm,hq',show
      (1/(4*t))*((carryBase d c+totalMean d r (coeffs d c)-S)^2+
        totalVar d r (coeffs d c)) =
      ((carryBase d c+totalMean d r (coeffs d c)-S)^2+
        totalVar d r (coeffs d c))/(4*t) by ring]

#print axioms actual_carry_eval
#print axioms coeff_head_telescope
#print axioms actual_signed_score_budget

end
end Swarm.BBFM7.ModerateCarry
