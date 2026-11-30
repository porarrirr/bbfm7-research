import Swarm.Contributions.BBFM7ReverseBernoulli

open Finset Swarm.BBFM7.ReverseBernoulli

namespace Swarm.BBFM7.PrimitiveVariation
noncomputable section

/-- The exact envelope gap for a triple, before zero padding. -/
def localGap (p a b c : ℝ) : ℝ :=
  b - envelope p a b - envelope p b c

def penalty (a c : ℝ) : ℝ :=
  a*(1-a)^2*(1+c)/(1+a)^2 + c*(c-1)^2*(1+a)/(1+c)^2

/-- The cancellation of the normalized harmonic penalties at ac=1
extends quantitatively to every monotone log-concave triple. -/
theorem penalty_le (a c : ℝ) (ha : 0 ≤ a) (hc : 1 ≤ c)
    (hd : 0 ≤ 1-a*c) :
    penalty a c ≤ (1-a)*(c-1)+(1-a*c)/2 := by
  let D := (1+a)^2*(1+c)^2
  let W := a^2*c^2+a^2*c+a^2+a*c^2-a*c+c^2
  have hc0 : 0 ≤ c := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : c^2*(a^2+1) ≤ W := by
    have h := add_nonneg (mul_nonneg (sq_nonneg a) (show 0 ≤ c+1 by linarith))
      (mul_nonneg (mul_nonneg ha hc0) (sub_nonneg.mpr hc))
    dsimp [W]
    nlinarith only [h]
  have hc2 : (1+c)^2 ≤ 4*c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0≤3*c+1 by linarith)]
  have ha2 : (1+a)^2 ≤ 2*(a^2+1) := by nlinarith only [sq_nonneg (a-1)]
  have hD8 : D ≤ 8*W := calc
    D ≤ (2*(a^2+1))*(4*c^2) :=
      mul_le_mul ha2 hc2 (sq_nonneg _) (by positivity)
    _ = 8*(c^2*(a^2+1)) := by ring
    _ ≤ 8*W := by linarith only [hW]
  have hid : D*((1-a)*(c-1)+(1-a*c)-penalty a c) =
      4*(1-a*c)*W := by
    dsimp [D,W,penalty]
    field_simp [show 1+a ≠ 0 by linarith,show 1+c ≠ 0 by linarith] <;> ring
  have hh := mul_nonneg hd (sub_nonneg.mpr hD8)
  apply (mul_le_mul_left₀ hD).mp
  nlinarith only [hid,hh]

/-- Positive quantitative gap from the preceding power-concavity inequality
at parameter q. The reverse parameter is exactly q+3. -/
theorem unit_gap_lower (q a c : ℝ) (hq : 1≤q) (ha : 0≤a) (ha1 : a≤1)
    (hc : 1≤c) (hpc : (1-a)*(c-1) ≤ q*(1-a*c)) :
    (1-a)^2 ≤ 20*q*(q+1)*localGap (q+3) a 1 c := by
  let u := 1-a
  let v := c-1
  let δ := 1-a*c
  let D := (1+a)*(1+c)
  have hu : 0≤u := by dsimp [u]; linarith
  have hu1 : u≤1 := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have huv := mul_nonneg hu hv
  have hpc' : u*v ≤ q*δ := hpc
  have hd : 0≤δ := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg (show 0<q by linarith) h
    linarith only [hh,hpc',huv]
  have hD : 0<D := by dsimp [D]; positivity
  have hden : D≤2*(2+v) := by
    dsimp [D,v]
    have hh := mul_le_mul_of_nonneg_right (show 1+a≤2 by linarith)
      (show 0≤1+c by linarith)
    nlinarith only [hh]
  have hsmall : u^2*D ≤ 10*q*δ := by
    by_cases h : u/2≤v
    · have hA : 4*u≤8*v := by linarith
      have hB := mul_nonneg (show 0≤2-2*u by linarith) hv
      have hC : u*(2*(2+v))≤10*v := by nlinarith only [hA,hB]
      have hE := (mul_le_mul_of_nonneg_left hden hu).trans hC
      have hF := mul_le_mul_of_nonneg_left hE hu
      have hG := mul_le_mul_of_nonneg_left hpc' (show (0:ℝ)≤10 by norm_num)
      nlinarith only [hF,hG]
    · have hd5 : D≤5 := by linarith only [hden,lt_of_not_ge h,hu1]
      have he : δ=u-v+u*v := by dsimp [δ,u,v]; ring
      have hdu : u/2≤δ := by linarith only [he,lt_of_not_ge h,huv]
      have hqd : δ≤q*δ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq) hd]
      have hu2 : u^2≤u := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu1)]
      calc
        u^2*D ≤ u^2*5 := mul_le_mul_of_nonneg_left hd5 (sq_nonneg u)
        _ ≤ 5*u := by linarith only [hu2]
        _ ≤ 10*δ := by linarith only [hdu]
        _ ≤ 10*q*δ := by linarith only [hqd]
  have hident : (q+1)*D*localGap (q+3) a 1 c =
      (q+1)*δ - penalty a c := by
    dsimp [D,δ,localGap,penalty,envelope]
    field_simp [show q+3-2≠0 by linarith,show a+1≠0 by linarith,
      show 1+a≠0 by linarith,show 1+c≠0 by linarith] <;> ring
  have hpen : penalty a c≤u*v+δ/2 := penalty_le a c ha hc hd
  have hgap : δ≤2*(q+1)*D*localGap (q+3) a 1 c := by
    nlinarith only [hident,hpen,hpc']
  have hh := mul_le_mul_of_nonneg_left hgap (show 0≤10*q by linarith)
  change u^2≤20*q*(q+1)*localGap (q+3) a 1 c
  apply (mul_le_mul_right₀ hD).mp
  nlinarith only [hsmall,hh]

lemma envelope_scale (p x y t : ℝ) (hp : 2<p) (hxy : 0<x+y) (ht : 0<t) :
    envelope p (t*x) (t*y) = t*envelope p x y := by
  have hs : 0<t*x+t*y := by rw [← mul_add]; positivity
  unfold envelope
  field_simp [ne_of_gt hs,ne_of_gt hxy,ne_of_gt ht,show p-2≠0 by linarith] <;> ring

theorem local_gap_lower (q a b c : ℝ) (hq : 1≤q) (ha : 0≤a) (hb : 0<b)
    (hab : a≤b) (hbc : b≤c) (hpc : (b-a)*(c-b)≤q*(b^2-a*c)) :
    (b-a)^2 ≤ 20*q*(q+1)*b*localGap (q+3) a b c := by
  have ha0 : 0≤a/b := div_nonneg ha hb.le
  have ha1 : a/b≤1 := (div_le_iff₀ hb).mpr (by simpa using hab)
  have hc1 : 1≤c/b := (le_div_iff₀ hb).mpr (by simpa using hbc)
  have hb2 : 0<b^2 := by positivity
  have he1 : b^2*((1-a/b)*(c/b-1))=(b-a)*(c-b) := by
    field_simp [hb.ne'] <;> ring
  have he2 : b^2*(q*(1-(a/b)*(c/b)))=q*(b^2-a*c) := by
    field_simp [hb.ne'] <;> ring
  have hp : (1-a/b)*(c/b-1)≤q*(1-(a/b)*(c/b)) := by
    apply (mul_le_mul_left₀ hb2).mp
    rw [he1,he2]
    exact hpc
  have hh := unit_gap_lower q (a/b) (c/b) hq ha0 ha1 hc1 hp
  have ha' : b*(a/b)=a := by field_simp [hb.ne']
  have hc' : b*(c/b)=c := by field_simp [hb.ne']
  have hA := envelope_scale (q+3) (a/b) 1 b (by linarith) (by linarith) hb
  have hB := envelope_scale (q+3) 1 (c/b) b (by linarith) (by linarith) hb
  rw [ha',mul_one] at hA
  rw [hc',mul_one] at hB
  have hscale : b*localGap (q+3) (a/b) 1 (c/b)=localGap (q+3) a b c := by
    unfold localGap
    nlinarith only [hA,hB]
  calc
    (b-a)^2 = b^2*(1-a/b)^2 := by field_simp [hb.ne'] <;> ring
    _ ≤ b^2*(20*q*(q+1)*localGap (q+3) (a/b) 1 (c/b)) :=
      mul_le_mul_of_nonneg_left hh hb2.le
    _ = 20*q*(q+1)*b*(b*localGap (q+3) (a/b) 1 (c/b)) := by ring
    _ = _ := by rw [hscale]

/-- Prefixes and negative second variation use the same zero extension
as the existing reverse-Bernoulli theorem. -/
def prefix (f : ℕ→ℝ) (k : ℕ) : ℝ := ∑ j∈range (k+1), f j
def negVar (f : ℕ→ℝ) (k : ℕ) : ℝ :=
  ∑ j∈range (k+1), max 0 (-diff (diff f) j)
def margin (f : ℕ→ℝ) (k : ℕ) : ℝ := f k-negVar f k

lemma back_nn (f : ℕ→ℝ) (hf : ∀ j,0≤f j) (j : ℕ) : 0≤back f j := by
  cases j with
  | zero => simp [back]
  | succ j => exact hf j

lemma prefix_nn (f : ℕ→ℝ) (hf : ∀ j,0≤f j) (k : ℕ) : 0≤prefix f k :=
  sum_nonneg fun j _ => hf j

lemma prefix_back (f : ℕ→ℝ) (k : ℕ) : prefix (back f) k+f k=prefix f k := by
  induction k with
  | zero => simp [prefix,back]
  | succ k ih =>
    have hA : prefix (back f) (k+1)=prefix (back f) k+f k := by
      simp only [prefix,sum_range_succ,back]
    have hB : prefix f (k+1)=prefix f k+f (k+1) := by
      simp only [prefix,sum_range_succ]
    rw [hA,hB,ih]

lemma diff_add_eq (f g : ℕ→ℝ) (j : ℕ) :
    diff (fun i=>f i+g i) j=diff f j+diff g j := by
  cases j <;> simp only [diff,back] <;> ring

lemma negVar_add_le (f g : ℕ→ℝ) (k : ℕ) :
    negVar (fun i=>f i+g i) k≤negVar f k+negVar g k := by
  unfold negVar
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have he : diff (fun i=>f i+g i) = fun i=>diff f i+diff g i :=
    funext (diff_add_eq f g)
  rw [he,diff_add_eq]
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · have hh := add_le_add (le_max_right (0:ℝ) (-diff (diff f) j))
      (le_max_right (0:ℝ) (-diff (diff g) j))
    linarith only [hh]

lemma perturb_second (T E : ℕ→ℝ) (j : ℕ) :
    -diff (diff (fun i=>T i-E i-back E i)) j =
      -T j+2*back T j-back (back T) j+
      E j-back E j-back (back E) j+back (back (back E)) j := by
  cases j with
  | zero => simp only [diff,back]; ring
  | succ j =>
    cases j with
    | zero => simp only [diff,back]; ring
    | succ j =>
      cases j with
      | zero => simp only [diff,back]; ring
      | succ j => simp only [diff,back]; ring

lemma perturb_reverse_second (T E : ℕ→ℝ) (j : ℕ) :
    -diff (diff (fun i=>E i+back E i-T i)) j =
      T j-2*back T j+back (back T) j-
      E j+back E j+back (back E) j-back (back (back E)) j := by
  cases j with
  | zero => simp only [diff,back]; ring
  | succ j =>
    cases j with
    | zero => simp only [diff,back]; ring
    | succ j =>
      cases j with
      | zero => simp only [diff,back]; ring
      | succ j => simp only [diff,back]; ring

/-- The two adjacent envelope errors cancel in their second difference.
This is sharper than applying a triangle inequality to both errors separately. -/
theorem perturb_cost (T E : ℕ→ℝ) (hT : ∀ j,0≤T j) (hE : ∀ j,0≤E j) (k : ℕ) :
    let d := fun i=>T i-E i-back E i
    negVar d k-d k≤2*prefix T k+2*prefix E k := by
  dsimp only
  have hsum : negVar (fun i=>T i-E i-back E i) k ≤
      2*prefix (back T) k+prefix E k+prefix (back (back (back E))) k := by
    unfold negVar prefix
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    rw [perturb_second]
    apply max_le
    · exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (back_nn T hT j)) (hE j))
        (back_nn _ (back_nn _ (back_nn E hE)) j)
    · linarith only [hT j,back_nn _ (back_nn T hT) j,
        back_nn E hE j,back_nn _ (back_nn E hE) j]
  have ht := prefix_back T k
  have he0 := prefix_back E k
  have he1 := prefix_back (back E) k
  have he2 := prefix_back (back (back E)) k
  linarith only [hsum,ht,he0,he1,he2,hT k,back_nn _ (back_nn E hE) k]

theorem perturb_reverse_cost (T E : ℕ→ℝ) (hT : ∀ j,0≤T j) (hE : ∀ j,0≤E j) (k : ℕ) :
    let d := fun i=>T i-E i-back E i
    negVar (fun i=>E i+back E i-T i) k+d k≤2*prefix T k+2*prefix E k := by
  dsimp only
  have hsum : negVar (fun i=>E i+back E i-T i) k ≤
      prefix T k+prefix (back (back T)) k+prefix (back E) k+
        prefix (back (back E)) k := by
    unfold negVar prefix
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    rw [perturb_reverse_second]
    apply max_le
    · exact add_nonneg (add_nonneg (add_nonneg (hT j) (back_nn _ (back_nn T hT) j))
          (back_nn E hE j)) (back_nn _ (back_nn E hE) j)
    · linarith only [back_nn T hT j,hE j,back_nn _ (back_nn _ (back_nn E hE)) j]
  have ht0 := prefix_back T k
  have ht1 := prefix_back (back T) k
  have he0 := prefix_back E k
  have he1 := prefix_back (back E) k
  linarith only [hsum,ht0,ht1,he0,he1,back_nn T hT k,hE k,back_nn E hE k]

/-- Exact two-sided stability of the full reverse-variation margin under
a nonnegative coefficient perturbation and its two adjacent envelope errors. -/
theorem margin_stability (g T E : ℕ→ℝ) (hT : ∀ j,0≤T j) (hE : ∀ j,0≤E j) (k : ℕ) :
    |margin (fun i=>g i+T i-E i-back E i) k-margin g k| ≤
      2*prefix T k+2*prefix E k := by
  let d := fun i=>T i-E i-back E i
  let e := fun i=>E i+back E i-T i
  have he : (fun i=>g i+T i-E i-back E i)=(fun i=>g i+d i) := by
    funext i
    dsimp [d]
    ring
  rw [he]
  have h1 := negVar_add_le g d k
  have h2 := negVar_add_le (fun i=>g i+d i) e k
  have h3 : (fun i=>(g i+d i)+e i)=g := by
    funext i
    dsimp [d,e]
    ring
  rw [h3] at h2
  have hc1 : negVar d k-d k≤2*prefix T k+2*prefix E k := perturb_cost T E hT hE k
  have hc2 : negVar e k+d k≤2*prefix T k+2*prefix E k :=
    perturb_reverse_cost T E hT hE k
  rw [abs_le]
  unfold margin
  constructor <;> linarith only [h1,h2,hc1,hc2]

/-- The bound for the actual gap needs only a bound on each adjacent
envelope increment, not any monotonicity of the gap itself. -/
theorem gap_margin_stability (p L : ℝ) (F T : ℕ→ℝ)
    (hT : ∀ j,0≤T j) (hL : 0≤L)
    (hE : ∀ j, let E := envelope p (F j+T j) (F (j+1)+T (j+1)) -
      envelope p (F j) (F (j+1))
      0≤E ∧ E≤L*(T j+T (j+1))) (k : ℕ) :
    |margin (gap p (fun j=>F j+T j)) k-margin (gap p F) k| ≤
      (2+4*L)*prefix T (k+1) := by
  let E := fun j=>envelope p (F j+T j) (F (j+1)+T (j+1)) -
    envelope p (F j) (F (j+1))
  have he : gap p (fun j=>F j+T j)=(fun j=>gap p F j+T j-E j-back E j) := by
    funext j
    cases j <;> simp only [gap,envSeq,back,E] <;> ring
  rw [he]
  have hh := margin_stability (gap p F) T E hT (fun j=>(hE j).1) k
  have hP : prefix T k≤prefix T (k+1) := by
    unfold prefix
    rw [sum_range_succ (fun j=>T j) (k+1)]
    linarith only [hT (k+1)]
  have hS : (∑ j∈range (k+1),T (j+1))≤prefix T (k+1) := by
    unfold prefix
    rw [sum_range_succ']
    linarith only [hT 0]
  have hE' : prefix E k≤L*(prefix T k+(∑ j∈range (k+1),T (j+1))) := by
    unfold prefix
    rw [← sum_add_distrib,mul_sum]
    exact sum_le_sum fun j _=>(hE j).2
  have hE'' : prefix E k≤2*L*prefix T (k+1) := by
    have hi := mul_le_mul_of_nonneg_left (add_le_add hP hS) hL
    nlinarith only [hE',hi]
  exact hh.trans (by linarith only [hP,hE''])

end
end Swarm.BBFM7.PrimitiveVariation

#print axioms Swarm.BBFM7.PrimitiveVariation.local_gap_lower
#print axioms Swarm.BBFM7.PrimitiveVariation.margin_stability
#print axioms Swarm.BBFM7.PrimitiveVariation.gap_margin_stability
