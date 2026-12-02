import Swarm.Contributions.BBFM7ClippedGeometricLaw

/-! Soundness of the actual rounded power and clipped variance operations
in DirectedScalarReplay. These lemmas concern the unmodified executable
definitions used by the 512-cell checker. -/

namespace Swarm.BBFM7.DirectedDeficitArithmetic

open DirectedExp DirectedScalarReplay ClippedGeometricLaw

noncomputable section

lemma down_nonneg (x : ℚ) (hx : 0 ≤ x) : 0 ≤ down x := by
  unfold down
  have hn : 0 ≤ ⌊x*(grid:ℚ)⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hx (Nat.cast_nonneg _))
  exact div_nonneg (by exact_mod_cast hn) (Nat.cast_nonneg _)

def Encl (p : ℚ × ℚ) (x : ℚ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ x ∧ x ≤ p.2

lemma encl_mul (a b : ℚ × ℚ) (x y : ℚ)
    (ha : Encl a x) (hb : Encl b y) :
    Encl (down (a.1*b.1),up (a.2*b.2)) (x*y) := by
  rcases ha with ⟨ha0,haL,haU⟩
  rcases hb with ⟨hb0,hbL,hbU⟩
  exact ⟨down_nonneg _ (mul_nonneg ha0 hb0),
    (down_le _).trans (mul_le_mul haL hbL hb0 (ha0.trans haL)),
    (mul_le_mul haU hbU (hb0.trans hbL) (ha0.trans (haL.trans haU))).trans
      (le_up _)⟩

/-- Fuel is justified by k < 2^fuel, not by an external run of log2.
The invariant includes the accumulator, so every rounded square and
odd multiplication in the actual evaluator is covered. -/
theorem powLoop_encl (r : ℚ) (fuel k : ℕ) (a b : ℚ × ℚ) (x y : ℚ)
    (ha : Encl a x) (hb : Encl b y) (hk : k < 2^fuel) :
    Encl (powLoop r fuel k a b) (x*y^k) := by
  induction fuel generalizing k a b x y with
  | zero =>
    have h0 : k=0 := by simp only [pow_zero] at hk; omega
    subst k
    simpa only [powLoop, pow_zero, mul_one] using ha
  | succ f ih =>
    by_cases h0 : k=0
    · subst k
      change Encl a (x*y^0)
      simpa only [pow_zero, mul_one] using ha
    · have hk' : k/2 < 2^f := by
        rw [pow_succ] at hk
        omega
      have hb' : Encl (down (b.1*b.1),up (b.2*b.2)) (y*y) :=
        encl_mul b b y y hb hb
      simp only [powLoop, ite_eq_right h0]
      by_cases ho : k%2=1
      · simp only [ite_eq_left ho]
        have h := ih (k/2) (down (a.1*b.1),up (a.2*b.2))
          (down (b.1*b.1),up (b.2*b.2)) (x*y) (y*y)
          (encl_mul a b x y ha hb) hb' hk'
        have he : (x*y)*(y*y)^(k/2) = x*y^k := by
          rw [← pow_two, ← pow_mul]
          calc
            _ = x*(y^(2*(k/2))*y) := by ring
            _ = x*y^k := by rw [← pow_succ, show 2*(k/2)+1=k by omega]
        rwa [he] at h
      · simp only [ite_eq_right ho]
        have h := ih (k/2) a (down (b.1*b.1),up (b.2*b.2))
          x (y*y) ha hb' hk'
        have he : x*(y*y)^(k/2) = x*y^k := by
          rw [← pow_two, ← pow_mul, show 2*(k/2)=k by omega]
        rwa [he] at h

theorem powBox_encl (r : ℚ) (K : ℕ) (hr : 0 ≤ r) :
    Encl (powBox r K) (r^K) := by
  unfold powBox
  simpa only [one_mul] using powLoop_encl r (Nat.log2 K+1) K (1,1) (r,r)
    1 r ⟨by norm_num, le_rfl, le_rfl⟩ ⟨hr, le_rfl, le_rfl⟩
    Nat.lt_log2_self

private lemma cast_le_up (x : ℚ) : (x:ℝ) ≤ (up x:ℝ) := by
  exact_mod_cast le_up x

private lemma cast_round_variance (e m : ℚ) :
    (e:ℝ)-(m:ℝ)*(m:ℝ) ≤ (up (max 0 (e-m*m)):ℝ) := by
  have h : e-m*m ≤ up (max 0 (e-m*m)) :=
    (le_max_right 0 (e-m*m)).trans (le_up _)
  exact_mod_cast h

/-- Abstract the two rounded power endpoints before real algebra. -/
private theorem geom_formula_sound (r l h : ℚ) (K : ℕ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hlq : l ≤ r^K) (hhq : r^K ≤ h) :
    let ml := max 0 (down (r*(1-h)/(1-r)))
    let mh := up (r*(1-l)/(1-r))
    let e2 := up (r*((1+r)-((2*(K:ℚ)+1)-(2*(K:ℚ)-1)*r)*l)/(1-r)^2)
    0 ≤ ml ∧ (ml:ℝ) ≤ clippedMean (r:ℝ) K ∧
      clippedMean (r:ℝ) K ≤ (mh:ℝ) ∧
      clippedSecond (r:ℝ) K-(clippedMean (r:ℝ) K)^2 ≤
        (up (max 0 (e2-ml*ml)):ℝ) := by
  let ml := max 0 (down (r*(1-h)/(1-r)))
  let mh := up (r*(1-l)/(1-r))
  let e2 := up (r*((1+r)-((2*(K:ℚ)+1)-(2*(K:ℚ)-1)*r)*l)/(1-r)^2)
  change 0 ≤ ml ∧ (ml:ℝ) ≤ clippedMean (r:ℝ) K ∧
    clippedMean (r:ℝ) K ≤ (mh:ℝ) ∧
    clippedSecond (r:ℝ) K-(clippedMean (r:ℝ) K)^2 ≤
      (up (max 0 (e2-ml*ml)):ℝ)
  have hrR : (0:ℝ) ≤ r := by exact_mod_cast hr
  have hr1R : (r:ℝ) < 1 := by exact_mod_cast hr1
  have hd : 0 < 1-(r:ℝ) := by linarith
  have hl : (l:ℝ) ≤ (r:ℝ)^K := by exact_mod_cast hlq
  have hh : (r:ℝ)^K ≤ (h:ℝ) := by exact_mod_cast hhq
  have hnn := clippedMean_nonneg (r:ℝ) hrR K
  have hml0 : (r:ℝ)*(1-h)/(1-r) ≤ clippedMean (r:ℝ) K := by
    rw [clippedMean_closed _ hr1R]
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) hrR
  have hmlD : ((down (r*(1-h)/(1-r))):ℝ) ≤ (r:ℝ)*(1-h)/(1-r) := by
    exact_mod_cast down_le (r*(1-h)/(1-r))
  have hml : (ml:ℝ) ≤ clippedMean (r:ℝ) K := by
    dsimp [ml]
    push_cast
    exact max_le hnn (hmlD.trans hml0)
  have hmh0 : clippedMean (r:ℝ) K ≤ (r:ℝ)*(1-l)/(1-r) := by
    rw [clippedMean_closed _ hr1R]
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hl 1) hrR
  have hmhU : (r:ℝ)*(1-l)/(1-r) ≤ (mh:ℝ) := by
    dsimp [mh]
    exact_mod_cast le_up (r*(1-l)/(1-r))
  have hc : 0 ≤ (2*(K:ℝ)+1)-(2*(K:ℝ)-1)*(r:ℝ) := by
    have he : (2*(K:ℝ)+1)-(2*(K:ℝ)-1)*(r:ℝ) =
        2*(K:ℝ)*(1-(r:ℝ))+(1+(r:ℝ)) := by ring
    rw [he]
    positivity
  have he2 : clippedSecond (r:ℝ) K ≤
      (r:ℝ)*((1+r)-((2*(K:ℝ)+1)-(2*(K:ℝ)-1)*(r:ℝ))*(l:ℝ))/(1-r)^2 := by
    rw [clippedSecond_closed _ hr1R]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hrR
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hl hc) _
  have he2U : (r:ℝ)*((1+r)-((2*(K:ℝ)+1)-(2*(K:ℝ)-1)*(r:ℝ))*(l:ℝ))/(1-r)^2 ≤
      (e2:ℝ) := by
    have hcast := cast_le_up
      (r*((1+r)-((2*(K:ℚ)+1)-(2*(K:ℚ)-1)*r)*l)/(1-r)^2)
    push_cast at hcast
    exact hcast
  have hmlq : 0 ≤ ml := le_max_left _ _
  have hmlR : (0:ℝ) ≤ ml := by exact_mod_cast hmlq
  have hsq := pow_le_pow_left₀ hmlR hml 2
  have hv : clippedSecond (r:ℝ) K-(clippedMean (r:ℝ) K)^2 ≤
      (e2:ℝ)-(ml:ℝ)*(ml:ℝ) := by
    nlinarith only [he2.trans he2U, hsq]
  have hvU : (e2:ℝ)-(ml:ℝ)*(ml:ℝ) ≤ (up (max 0 (e2-ml*ml)):ℝ) := by
    exact cast_round_variance e2 ml
  exact ⟨hmlq,hml,hmh0.trans hmhU,hv.trans hvU⟩

/-- Exact comparator statistics for the original evaluator. -/
theorem geom_sound (r : ℚ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ (geom r K).1 ∧
    ((geom r K).1:ℝ) ≤ clippedMean (r:ℝ) K ∧
    clippedMean (r:ℝ) K ≤ ((geom r K).2.1:ℝ) ∧
    clippedSecond (r:ℝ) K-(clippedMean (r:ℝ) K)^2 ≤ ((geom r K).2.2:ℝ) := by
  cases he : powBox r K with
  | mk l h =>
    have hp := powBox_encl r K hr
    rw [he] at hp
    simpa only [geom, he] using geom_formula_sound r l h K hr hr1 hp.2.1 hp.2.2

/-- The variance is nonnegative for the precise clipped law; this is
needed when summing outward products, not a statistical assumption. -/
theorem clipped_var_nonneg (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ clippedSecond r K-(clippedMean r K)^2 := by
  let M := clippedMean r K
  have hp := clip_mono r K hr hr1 (fun _ => 0)
    (fun i => ((i:ℝ)-M)^2) (fun i => sq_nonneg _)
  rw [clip_const] at hp
  have he : (fun i : ℕ => ((i:ℝ)-M)^2) =
      (fun i : ℕ => 1*(i:ℝ)^2+(-2*M)*(i:ℝ)+M^2) := by
    funext i
    ring
  rw [he, clip_linear, clip_first, clip_second] at hp
  dsimp [M] at hp
  linarith only [hp]

#print axioms powBox_encl
#print axioms geom_sound
#print axioms clipped_var_nonneg

end
end Swarm.BBFM7.DirectedDeficitArithmetic
