import Swarm.Contributions.BBFM7SourceFourierTail

/-! Stronger high-arc bound for the literal source and both positive-core
families. Two nonroot layers handle the lower arc, and a quarter-lag
root split handles the upper arc. No numerical certificate or LC premise. -/

open Polynomial Finset BinaryResearch
open scoped BigOperators
open Swarm.BBFM7.LiteralDyadicPaths Swarm.BBFM7.SourceFourierTail

namespace Swarm.BBFM7.SharpHighArc

noncomputable section

private lemma variance_interval (y l a : ℝ)
    (hl : l ≤ y) (hy : y ≤ 1) (ha : 0 ≤ a) (ha4 : a ≤ 1/4)
    (hb : a*(1+l)^2 ≤ l) : a*(1+y)^2 ≤ y := by
  have h1 : 2+y+l ≤ 4 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  have h3 : 0 ≤ 1-a*(2+y+l) := by linarith
  have hh := mul_nonneg (sub_nonneg.mpr hl) h3
  nlinarith only [hh,hb]

private lemma var_root (z : ℝ) (hz : 3/4 ≤ z) (hz1 : z ≤ 1) :
    (6/25:ℝ)*(1+z)^2 ≤ z :=
  variance_interval z (3/4) (6/25) hz hz1 (by norm_num) (by norm_num) (by norm_num)

private lemma var_two_four (z : ℝ) (hz : 3/4 ≤ z) (hz1 : z ≤ 1) :
    (9/50:ℝ)*(1+z^2)^2 ≤ z^2 ∧ (9/50:ℝ)*(1+z^4)^2 ≤ z^4 := by
  have hz0 : 0 ≤ z := by linarith
  have h2 := pow_le_pow_left₀ (show 0 ≤ (3/4:ℝ) by norm_num) hz 2
  have h4 := pow_le_pow_left₀ (show 0 ≤ (3/4:ℝ) by norm_num) hz 4
  have hu2 : z^2 ≤ 1 := by simpa using pow_le_pow_left₀ hz0 hz1 2
  have hu4 : z^4 ≤ 1 := by simpa using pow_le_pow_left₀ hz0 hz1 4
  constructor
  · exact variance_interval _ (81/256) (9/50) (by norm_num at h2 ⊢; linarith)
      hu2 (by norm_num) (by norm_num) (by norm_num)
  · exact variance_interval _ (81/256) (9/50) (by norm_num at h4 ⊢; linarith)
      hu4 (by norm_num) (by norm_num) (by norm_num)

private lemma var_eight (z : ℝ) (hz : 3/4 ≤ z) (hz1 : z ≤ 1) :
    (2/25:ℝ)*(1+z^8)^2 ≤ z^8 := by
  have hz0 : 0 ≤ z := by linarith
  have h8 := pow_le_pow_left₀ (show 0 ≤ (3/4:ℝ) by norm_num) hz 8
  have hu8 : z^8 ≤ 1 := by simpa using pow_le_pow_left₀ hz0 hz1 8
  exact variance_interval _ (1/10) (2/25) (by norm_num at h8 ⊢; linarith)
    hu8 (by norm_num) (by norm_num) (by norm_num)

private lemma sin_quarter_half (x : ℝ) (hl : 1/4 ≤ x) (hu : x ≤ 1/2) :
    (23/96:ℝ) ≤ Real.sin x := by
  have hx : 0 ≤ x := by linarith
  have hsq : x^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1/2+x by linarith)]
  have hc := mul_le_mul_of_nonneg_right hsq hx
  have hs := Real.sin_ge_sub_cube hx
  nlinarith only [hc,hs,hl]

private lemma sin_half_one (x : ℝ) (hl : 1/2 ≤ x) (hu : x ≤ 1) :
    (5/12:ℝ) ≤ Real.sin x := by
  have hx : 0 ≤ x := by linarith
  have hsq : x^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+x by linarith)]
  have hc := mul_le_mul_of_nonneg_right hsq hx
  have hs := Real.sin_ge_sub_cube hx
  nlinarith only [hc,hs,hl]

private lemma sin_one_two (x : ℝ) (hl : 1 ≤ x) (hu : x ≤ 2) :
    (2/3:ℝ) ≤ Real.sin x := by
  have hq : 0 ≤ x^2+2*x-2 := by nlinarith only [sq_nonneg x,hl]
  have hp := mul_nonneg (sub_nonneg.mpr hu) hq
  have hs := Real.sin_ge_sub_cube (show 0 ≤ x by linarith)
  nlinarith only [hp,hs]

private lemma cos_of_sin (x a : ℝ) (ha : 0 ≤ a) (hs : a ≤ Real.sin x) :
    2*a^2 ≤ 1-Real.cos (2*x) := by
  have h := pow_le_pow_left₀ ha hs 2
  nlinarith only [Real.cos_two_mul_eq_one_sub x,h]

private lemma circle_pow (lam theta : ℝ) (n : ℕ) :
    (Complex.exp ⟨-lam,theta⟩)^n =
      Complex.exp ⟨-lam*(n:ℝ),theta*(n:ℝ)⟩ := by
  induction n with
  | zero => simp; change (1 : ℂ) = Complex.exp 0; simp
  | succ n ih =>
    rw [pow_succ, ih, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · change -lam*(n:ℝ)+(-lam) = -lam*((n+1:ℕ):ℝ)
      push_cast
      ring
    · change theta*(n:ℝ)+theta = theta*((n+1:ℕ):ℝ)
      push_cast
      ring

private lemma budget (y x a c b : ℝ)
    (hy : 0 ≤ y) (hc0 : 0 ≤ c)
    (hv : a*(1+y)^2 ≤ y) (hc : c ≤ 1-Real.cos x)
    (hb : b ≤ 2*a*c) :
    b*(1+y)^2 ≤ 2*y*(1-Real.cos x) := by
  have hp := mul_le_mul hv hc hc0 hy
  calc
    _ ≤ (2*a*c)*(1+y)^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ ≤ _ := by nlinarith only [hp]

private lemma circle_factor_sq (lam theta : ℝ) (w : ℕ) (b : ℝ)
    (hb : b*(1+(Real.exp (-lam))^w)^2 ≤
      2*(Real.exp (-lam))^w*(1-Real.cos (theta*(w:ℝ)))) :
    ‖1+(Complex.exp ⟨-lam,theta⟩)^w‖^2 ≤
      Real.exp (-b)*(1+(Real.exp (-lam))^w)^2 := by
  let t : ℂ := Complex.exp ⟨-lam,theta⟩
  let z : ℝ := Real.exp (-lam)
  have ht : ‖t‖ = z := Complex.norm_exp _
  have htw : ‖t^w‖ = z^w := by rw [norm_pow, ht]
  have hreal : (t^w).re = z^w*Real.cos (theta*(w:ℝ)) := by
    dsimp [t,z]
    rw [circle_pow, Complex.exp_re, ← Real.exp_nat_mul]
    change Real.exp (-lam*(w:ℝ))*Real.cos (theta*(w:ℝ)) = _
    rw [show -lam*(w:ℝ) = (w:ℝ)*(-lam) by ring]
  have hn := norm_add_one_sq (t^w) (z^w) htw
  rw [hreal] at hn
  change b*(1+z^w)^2 ≤ 2*z^w*(1-Real.cos (theta*(w:ℝ))) at hb
  change ‖1+t^w‖^2 ≤ Real.exp (-b)*(1+z^w)^2
  calc
    _ ≤ (1-b)*(1+z^w)^2 := by nlinarith only [hn,hb]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp (-b)]) (sq_nonneg _)

private lemma factor_unsquare (v y b : ℝ) (hv : 0 ≤ v) (hy : 0 ≤ y)
    (h : v^2 ≤ Real.exp (-(2*b))*(1+y)^2) :
    v ≤ Real.exp (-b)*(1+y) := by
  apply (sq_le_sq₀ hv (by positivity)).mp
  calc
    _ ≤ Real.exp (-(2*b))*(1+y)^2 := h
    _ = _ := by
      rw [mul_pow, pow_two (Real.exp (-b)), ← Real.exp_add]
      congr 2; ring

/-- Both actual group alternatives at each of the two nonroot layers.
The doubled stride at layer 4 is allowed to have angle as large as 4. -/
theorem middle_groups (lam theta : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1/4)
    (ht0 : 1/4 ≤ theta) (ht1 : theta ≤ 1/2) :
    let t := Complex.exp ⟨-lam,theta⟩
    let z := Real.exp (-lam)
    ‖1+t^2‖^2 ≤ Real.exp (-(1/25:ℝ))*(1+z^2)^2 ∧
    ‖1+t^4‖ ≤ Real.exp (-(1/25:ℝ))*(1+z^4) ∧
    ‖1+t^4‖^2 ≤ Real.exp (-(7/100:ℝ))*(1+z^4)^2 ∧
    ‖1+t^8‖ ≤ Real.exp (-(7/100:ℝ))*(1+z^8) := by
  let z := Real.exp (-lam)
  have hz : 3/4 ≤ z := by dsimp [z]; linarith only [hu,Real.add_one_le_exp (-lam)]
  have hz1 : z ≤ 1 := by dsimp [z]; simpa using Real.exp_le_exp.mpr (show -lam ≤ 0 by linarith)
  obtain ⟨hv2,hv4⟩ := var_two_four z hz hz1
  have hv8 := var_eight z hz hz1
  have hc2 : 2*(23/96:ℝ)^2 ≤ 1-Real.cos (theta*(2:ℝ)) := by
    simpa only [mul_comm 2 theta] using cos_of_sin theta (23/96) (by norm_num)
      (sin_quarter_half theta ht0 ht1)
  have hc4 : 2*(5/12:ℝ)^2 ≤ 1-Real.cos (theta*(4:ℝ)) := by
    have h := cos_of_sin (2*theta) (5/12) (by norm_num)
      (sin_half_one (2*theta) (by linarith) (by linarith))
    rwa [show 2*(2*theta)=theta*4 by ring] at h
  have hc8 : 2*(2/3:ℝ)^2 ≤ 1-Real.cos (theta*(8:ℝ)) := by
    have h := cos_of_sin (4*theta) (2/3) (by norm_num)
      (sin_one_two (4*theta) (by linarith) (by linarith))
    rwa [show 2*(4*theta)=theta*8 by ring] at h
  have h2 := budget (z^2) (theta*2) (9/50) (2*(23/96)^2) (1/25)
    (by positivity) (by norm_num) hv2 hc2 (by norm_num)
  have h4a := budget (z^4) (theta*4) (9/50) (2*(5/12)^2) (2*(1/25))
    (by positivity) (by norm_num) hv4 hc4 (by norm_num)
  have h4b := budget (z^4) (theta*4) (9/50) (2*(5/12)^2) (7/100)
    (by positivity) (by norm_num) hv4 hc4 (by norm_num)
  have h8 := budget (z^8) (theta*8) (2/25) (2*(2/3)^2) (2*(7/100))
    (by positivity) (by norm_num) hv8 hc8 (by norm_num)
  dsimp
  refine ⟨circle_factor_sq lam theta 2 (1/25) (by norm_num at h2 ⊢; exact h2), ?_, ?_, ?_⟩
  · apply factor_unsquare _ _ (1/25) (norm_nonneg _) (by positivity)
    exact circle_factor_sq lam theta 4 (2*(1/25)) (by norm_num at h4a ⊢; exact h4a)
  · exact circle_factor_sq lam theta 4 (7/100) (by norm_num at h4b ⊢; exact h4b)
  · apply factor_unsquare _ _ (7/100) (norm_nonneg _) (by positivity)
    exact circle_factor_sq lam theta 8 (2*(7/100)) (by norm_num at h8 ⊢; exact h8)

theorem middle_scalar (m : ℕ) (hm : 2048 ≤ m) :
    (Real.exp (-(1/25:ℝ)))^(m/2)*(Real.exp (-(7/100:ℝ)))^((m/2)/2) ≤ Real.exp (-(m:ℝ)/30) := by
  have h1 : (m:ℝ) ≤ 2*((m/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
  have h2 : (m:ℝ) ≤ 4*(((m/2)/2:ℕ):ℝ)+3 := by
    exact_mod_cast (show m ≤ 4*((m/2)/2)+3 by omega)
  have hmr : (2048:ℝ) ≤ m := by exact_mod_cast hm
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [h1,h2,hmr]

/-- Literal deterministic middle-arc damping. No root lag event,
and no root deletion penalty: the retained scales are 2 and 4. -/
theorem middle_family (d m lo q : ℕ) (hm : 2048 ≤ m)
    (lam theta : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1/4)
    (ht0 : 1/4 ≤ theta) (ht1 : theta ≤ 1/2) :
    ‖evalC (Complex.exp ⟨-lam,theta⟩) (family (d+2) m lo q)‖ ≤
      Real.exp (-(m:ℝ)/30)*evalR (Real.exp (-lam)) (family (d+2) m lo q) := by
  let t : ℂ := Complex.exp ⟨-lam,theta⟩
  let z : ℝ := Real.exp (-lam)
  let G := Real.exp (-(1/25:ℝ))
  let H := Real.exp (-(7/100:ℝ))
  have ht : ‖t‖ = z := Complex.norm_exp _
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  obtain ⟨g1,g2,g3,g4⟩ := middle_groups lam theta hl hu ht0 ht1
  have hg (i : ℕ) (hi : i ∈ range (m+1-lo)) :
      ‖complexTerm t (d+2) m lo q i‖ ≤
        Real.exp (-(m:ℝ)/30)*realTerm z (d+2) m lo q i := by
    have hj : lo+i ≤ m := by have := mem_range.mp hi; omega
    have hs := two_layer_envelope t z G H ht (by positivity) (by positivity)
      d (m/2) ((lo+i)/2) 2 (by omega) g1 g2 g3 g4
    have hs0 := (norm_nonneg _).trans (norm_eval_paths_le t z ht (d+2) (m/2) ((lo+i)/2) 2)
    have hroot : ‖1+t‖ ≤ 1+z := by simpa using factor_bound t z ht 1
    unfold complexTerm realTerm
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ ((1+z)^(2*(lo+i)-q)*(1+z^2)^(m-(lo+i))) *
            ((G^(m/2)*H^((m/2)/2))*evalR z (paths (d+2) (m/2) ((lo+i)/2) 2)) := by
        apply mul_le_mul
        · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hroot _)
            (pow_le_pow_left₀ (norm_nonneg _) (factor_bound t z ht 2) _)
            (by positivity) (by positivity)
        · exact hs
        · positivity
        · positivity
      _ = (G^(m/2)*H^((m/2)/2)) *
            ((1+z)^(2*(lo+i)-q)*(1+z^2)^(m-(lo+i))*
              evalR z (paths (d+2) (m/2) ((lo+i)/2) 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (middle_scalar m hm) (by positivity)
  change ‖evalC t (family (d+2) m lo q)‖ ≤
    Real.exp (-(m:ℝ)/30)*evalR z (family (d+2) m lo q)
  rw [eval_family_C,eval_family_R,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum hg)

private lemma upper_cos (theta : ℝ) (ht0 : 1/2 ≤ theta) (ht1 : theta ≤ Real.pi) :
    Real.cos theta ≤ 8/9 := by
  have h := cos_of_sin (1/4) (23/96) (by norm_num)
    (sin_quarter_half (1/4) (by norm_num) (by norm_num))
  norm_num at h
  have h0 : Real.cos (1/2) ≤ 8/9 := by linarith only [h]
  exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) ht1 ht0).trans h0

private lemma upper_unit (t : ℂ) (z : ℝ) (ht : ‖t‖ = z)
    (hz : 3/4 ≤ z) (hz1 : z ≤ 1) (hre : t.re ≤ (8/9)*z) :
    ‖1+t‖ ≤ Real.exp (-(2/75:ℝ))*(1+z) := by
  have hv := var_root z hz hz1
  have hn := norm_add_one_sq t z ht
  apply factor_unsquare _ _ (2/75) (norm_nonneg _) (by linarith)
  calc
    _ ≤ (1-(2*(2/75)):ℝ)*(1+z)^2 := by nlinarith only [hv,hn,hre]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp (-(2*(2/75):ℝ))]) (sq_nonneg _)

private lemma upper_ratio (z : ℝ) (hz : 3/4 ≤ z) (hz1 : z ≤ 1) :
    tiltRatio z 1 ≤ 5/8 := by
  have hv := var_root z hz hz1
  unfold tiltRatio
  simp only [pow_one,Nat.mul_one]
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  nlinarith only [hv,sq_nonneg (1+z)]

private lemma upper_good_scalar (m j q : ℕ) (hm : 2048 ≤ m)
    (hj : m-m/4 ≤ j) (hq : q ≤ 2) :
    (Real.exp (-(2/75:ℝ)))^(2*j-q) ≤ Real.exp (-(m:ℝ)/30) := by
  have hn : 3*m ≤ 2*(2*j-q)+4 := by omega
  have hnr : 3*(m:ℝ) ≤ 2*((2*j-q:ℕ):ℝ)+4 := by exact_mod_cast hn
  have hmr : (2048:ℝ) ≤ m := by exact_mod_cast hm
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  linarith only [hnr,hmr]

private lemma upper_bad_scalar (m : ℕ) (hm : 2048 ≤ m) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 5/8) :
    r^(m/4) ≤ Real.exp (-(m:ℝ)/30) := by
  have h : r ≤ Real.exp (-(3:ℝ)/8) :=
    by linarith only [hr1,Real.add_one_le_exp (-(3:ℝ)/8)]
  have hn : (m:ℝ) ≤ 4*((m/4:ℕ):ℝ)+3 := by
    exact_mod_cast (show m ≤ 4*(m/4)+3 by omega)
  have hmr : (2048:ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ (Real.exp (-(3:ℝ)/8))^(m/4) := pow_le_pow_left₀ hr h _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      linarith only [hn,hmr]

/-- Upper arc: the exact root cutoff l>=floor(m/4) is exponentially
rare; the other paths retain at least 3m/2-2 unit factors. -/
theorem upper_family (d m lo q : ℕ) (hm : 2048 ≤ m)
    (hlo : lo ≤ 1) (hq : q ≤ 2*lo) (t : ℂ) (z : ℝ)
    (ht : ‖t‖ = z) (hz : 3/4 ≤ z) (hz1 : z ≤ 1)
    (hre : t.re ≤ (8/9)*z) :
    ‖evalC t (family d m lo q)‖ ≤ 2*Real.exp (-(m:ℝ)/30)*evalR z (family d m lo q) := by
  have hz0 : 0 ≤ z := by linarith
  let h := m/4
  let n := m+1-lo
  let nb := m-h+1-lo
  let ng := n-nb
  let E := Real.exp (-(m:ℝ)/30)
  let f := realTerm z d m lo q
  let g := fun i => ‖complexTerm t d m lo q i‖
  have hn : n = nb+ng := by dsimp [n,nb,ng,h]; omega
  have hf (i : ℕ) : 0 ≤ f i := (norm_nonneg _).trans (term_plain t z ht d m lo q i)
  have hplain (i : ℕ) : g i ≤ f i := term_plain t z ht d m lo q i
  have hgood (i : ℕ) : g (nb+i) ≤ E*f (nb+i) := by
    have hj : m-m/4 ≤ lo+(nb+i) := by dsimp [nb,h]; omega
    exact (term_norm_bound t z ht d m lo q (nb+i) _
      (Real.exp_pos _).le (upper_unit t z ht hz hz1 hre)).trans
      (mul_le_mul_of_nonneg_right (upper_good_scalar m (lo+(nb+i)) q hm hj (by omega)) (hf _))
  have hb : (∑ i ∈ range nb, f i) ≤ E*(∑ i ∈ range n, f i) := by
    have h1 := root_bad_le z hz0 d m lo q h hq (by dsimp [h]; omega)
      (by dsimp [h]; omega)
    rw [eval_family_R] at h1
    have hr := upper_bad_scalar m hm (tiltRatio z 1) (tiltRatio_nonneg z hz0 1)
      (upper_ratio z hz hz1)
    exact h1.trans (mul_le_mul_of_nonneg_right hr (sum_nonneg (fun i _ => hf i)))
  have hgSum : (∑ i ∈ range n, g i) ≤
      (∑ i ∈ range nb, f i)+E*(∑ i ∈ range n, f i) := by
    rw [hn,sum_range_add,sum_range_add]
    have hb' : (∑ i ∈ range nb, g i) ≤ ∑ i ∈ range nb, f i :=
      sum_le_sum (fun i _ => hplain i)
    have hg' : (∑ i ∈ range ng, g (nb+i)) ≤ E*(∑ i ∈ range ng, f (nb+i)) := by
      rw [mul_sum]
      exact sum_le_sum (fun i _ => hgood i)
    have hB : 0 ≤ ∑ i ∈ range nb, f i := sum_nonneg (fun i _ => hf i)
    calc
      _ ≤ (∑ i ∈ range nb, f i)+E*(∑ i ∈ range ng, f (nb+i)) :=
        add_le_add hb' hg'
      _ ≤ _ := by
        have hE := mul_nonneg (Real.exp_pos (-(m:ℝ)/30)).le hB
        change 0 ≤ E*(∑ i ∈ range nb, f i) at hE
        linarith only [hE]
  rw [eval_family_C,eval_family_R]
  calc
    _ ≤ ∑ i ∈ range n, g i := norm_sum_le _ _
    _ ≤ (∑ i ∈ range nb, f i)+E*(∑ i ∈ range n, f i) := hgSum
    _ ≤ E*(∑ i ∈ range n, f i)+E*(∑ i ∈ range n, f i) :=
      add_le_add_left hb _
    _ = _ := by dsimp [E]; ring

/-- Actual family, full high arc, fourfold lower row threshold and
fivefold faster exponential damping than the verified #206 bound. -/
theorem sharp_family (d m lo q : ℕ) (hm : 2048 ≤ m)
    (hlo : lo ≤ 1) (hq : q ≤ 2*lo) (lam theta : ℝ)
    (hl : 0 ≤ lam) (hu : lam ≤ 1/4)
    (ht0 : 1/4 ≤ theta) (ht1 : theta ≤ Real.pi) :
    ‖evalC (Complex.exp ⟨-lam,theta⟩) (family (d+2) m lo q)‖ ≤
      2*Real.exp (-(m:ℝ)/30)*evalR (Real.exp (-lam)) (family (d+2) m lo q) := by
  let t : ℂ := Complex.exp ⟨-lam,theta⟩
  let z := Real.exp (-lam)
  have ht : ‖t‖ = z := Complex.norm_exp _
  have hz : 3/4 ≤ z := by dsimp [z]; linarith only [hu,Real.add_one_le_exp (-lam)]
  have hz1 : z ≤ 1 := by dsimp [z]; simpa using Real.exp_le_exp.mpr (show -lam ≤ 0 by linarith)
  by_cases h : theta ≤ 1/2
  · have hh := middle_family d m lo q hm lam theta hl hu ht0 h
    have hn : 0 ≤ evalR z (family (d+2) m lo q) := by
      rw [eval_family_R]
      exact sum_nonneg (fun i _ => (norm_nonneg _).trans (term_plain t z ht (d+2) m lo q i))
    exact hh.trans (by
      have hp := mul_nonneg (Real.exp_pos (-(m:ℝ)/30)).le hn
      change Real.exp (-(m:ℝ)/30)*evalR z (family (d+2) m lo q) ≤
        2*Real.exp (-(m:ℝ)/30)*evalR z (family (d+2) m lo q)
      linarith only [hp])
  · have hre : t.re ≤ (8/9)*z := by
      change (Complex.exp ⟨-lam,theta⟩).re ≤ _
      rw [Complex.exp_re]
      change z*Real.cos theta ≤ _
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (upper_cos theta (by linarith) ht1) (Real.exp_pos (-lam)).le
    exact upper_family (d+2) m lo q hm hlo hq t z ht hz hz1 hre

theorem sharp_source (d m : ℕ) (hm : 2048 ≤ m) (hd : m < 2^(d+3))
    (lam theta : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1/4)
    (ht0 : 1/4 ≤ theta) (ht1 : theta ≤ Real.pi) :
    ‖evalC (Complex.exp ⟨-lam,theta⟩) (numB (2*m))‖ ≤
      2*Real.exp (-(m:ℝ)/30)*evalR (Real.exp (-lam)) (numB (2*m)) := by
  have h := sharp_family d m 0 0 hm (by decide) (by decide) lam theta hl hu ht0 ht1
  rwa [family_source,paths_eq_numB (d+3) m hd] at h

theorem sharp_core (d m : ℕ) (hm : 2048 ≤ m)
    (lam theta : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1/4)
    (ht0 : 1/4 ≤ theta) (ht1 : theta ≤ Real.pi) :
    ‖evalC (Complex.exp ⟨-lam,theta⟩) (rootCore (d+2) m)‖ ≤
      2*Real.exp (-(m:ℝ)/30)*evalR (Real.exp (-lam)) (rootCore (d+2) m) := by
  have h := sharp_family d m 1 2 hm (by decide) (by decide) lam theta hl hu ht0 ht1
  rwa [family_core] at h

theorem sharp_once_core (d m : ℕ) (hm : 2048 ≤ m)
    (lam theta : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1/4)
    (ht0 : 1/4 ≤ theta) (ht1 : theta ≤ Real.pi) :
    ‖evalC (Complex.exp ⟨-lam,theta⟩) ((1+X)*rootCore (d+2) m)‖ ≤
      2*Real.exp (-(m:ℝ)/30)*evalR (Real.exp (-lam)) ((1+X)*rootCore (d+2) m) := by
  have h := sharp_family d m 1 1 hm (by decide) (by decide) lam theta hl hu ht0 ht1
  rwa [family_once_core] at h

private theorem sharp_volume (m : ℝ) (hm : 2048 ≤ m) :
    m^3*Real.exp (-m/30) ≤ (2048:ℝ)^3*Real.exp (-2048/30) := by
  have hm0 : 0 ≤ m := by linarith
  have h : m/2048 ≤ Real.exp ((m-2048)/90) := by
    linarith only [hm, Real.add_one_le_exp ((m-2048)/90)]
  have h3 := pow_le_pow_left₀ (show 0 ≤ m/2048 by positivity) h 3
  rw [← Real.exp_nat_mul,div_pow] at h3
  have hh := (div_le_iff₀ (by norm_num : 0 < (2048:ℝ)^3)).mp h3
  rw [show ((3:ℕ):ℝ)*((m-2048)/90) = (m-2048)/30 by ring] at hh
  calc
    _ ≤ ((2048:ℝ)^3*Real.exp ((m-2048)/30))*Real.exp (-m/30) :=
      mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using hh) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 1; ring

/-- Tail scalar for N>=4, after bounding pi by 4 and the lattice
multiplier by beta^2. It is stronger than 10^-11 at m>=2048. -/
theorem sharp_tail_scalar (m : ℝ) (hm : 2048 ≤ m) :
    (16/3:ℝ)*m^3*Real.exp (-m/30) < 1/10^18 := by
  have hp : (2:ℝ)^96 ≤ (Real.exp (7/10))^96 :=
    pow_le_pow_left₀ (by norm_num) exp_point_seven_gt_two.le _
  rw [← Real.exp_nat_mul] at hp
  have hE : Real.exp (-(2048:ℝ)/30) < 1/(2:ℝ)^96 := by
    have he : Real.exp ((96:ℝ)*(7/10)) < Real.exp (2048/30) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hb := hp.trans_lt he
    rw [show -(2048:ℝ)/30 = -(2048/30) by ring,Real.exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hb
  calc
    _ = (16/3:ℝ)*(m^3*Real.exp (-m/30)) := by ring
    _ ≤ (16/3:ℝ)*((2048:ℝ)^3*Real.exp (-2048/30)) :=
      mul_le_mul_of_nonneg_left (sharp_volume m hm) (by norm_num)
    _ < (16/3:ℝ)*((2048:ℝ)^3*(1/(2:ℝ)^96)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hE (by norm_num)) (by norm_num)
    _ < _ := by norm_num

end

#print axioms middle_groups
#print axioms sharp_source
#print axioms sharp_core
#print axioms sharp_once_core
#print axioms sharp_tail_scalar

end Swarm.BBFM7.SharpHighArc
