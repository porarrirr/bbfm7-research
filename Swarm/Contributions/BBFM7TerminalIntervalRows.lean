import Swarm.Contributions.BBFM7TerminalIntervalMoments
import Swarm.Contributions.BBFM7TerminalLiteralResidue

/-! Continuous interval soundness of the actual moderate-tilt row data.
This module bounds the exact Bernoulli tilt ratio and the score of a
binary merge using the directed rawRow fields, not sampled endpoints. -/

namespace Swarm.BBFM7.TerminalIntervalDP
open Swarm.BBFM7.PositiveCarryReplay
noncomputable section

lemma upAt_le_add_inv (s : ℕ) (hs : 0<s) (x : ℚ) :
    upAt s x ≤ x+1/(s:ℚ) := by
  have hsp : (0:ℚ)<s := by exact_mod_cast hs
  have h := Int.lt_floor_add_one (-x*(s:ℚ))
  unfold upAt downAt
  rw [← neg_div]
  apply (div_le_iff₀ hsp).2
  calc
    _ ≤ x*(s:ℚ)+1 := by linarith only [h]
    _ = _ := by field_simp

lemma up_le_add_inv (x : ℚ) : up x ≤ x+1/(grid:ℚ) :=
  upAt_le_add_inv grid (by decide) x

def bern (x : ℝ) : ℝ := x/(1+x)

lemma bern_mono {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    bern x≤bern y := by
  unfold bern
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  linarith only [hxy]

lemma bern_half {x : ℝ} (hx : 0≤x) (h1 : x≤1) : bern x≤1/2 := by
  unfold bern
  apply (div_le_iff₀ (by linarith : 0<1+x)).2
  linarith

lemma bern_diff {x : ℝ} (hx : 0≤x) :
    bern x-bern (x*x) = x*(1-x)/((1+x)*(1+x*x)) := by
  have h1 : 1+x≠0 := ne_of_gt (by linarith)
  have h2 : 1+x*x≠0 := ne_of_gt (by positivity)
  unfold bern
  field_simp [h1,h2]; ring

lemma bern_var_mono {p q : ℝ} (hpq : p≤q) (hq : q≤1/2) :
    p*(1-p)≤q*(1-q) := by
  have h : 0≤1-p-q := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) h]

/-- Both the lower and upper exact tilt endpoints are controlled on the
entire continuous moderate domain. The ac field is an upper coefficient
for the nonnegative actual mean loss per lag. -/
theorem rawRow_sound (zl zu : ℚ) (z : ℝ) (i : ℕ)
    (hl : 0≤zl) (hu : zu≤8/9)
    (hzl : (zl:ℝ)≤z) (hzu : z≤(zu:ℝ)) :
    Encl (rawRow zl zu i).ratio
      (TerminalResidueMixture.actualRatio z i) ∧
    0≤(rawRow zl zu i).ac ∧
    0≤2*(2^i:ℝ)*(bern (z^(2^i:ℕ))-bern ((z^(2^i:ℕ))^2)) ∧
    2*(2^i:ℝ)*(bern (z^(2^i:ℕ))-bern ((z^(2^i:ℕ))^2))≤
      ((rawRow zl zu i).ac:ℝ) := by
  let n : ℕ := 2^i
  let x : ℚ := zl^n
  let y : ℚ := zu^n
  let t : ℝ := z^n
  let pl := down (x/(1+x))
  let ph := up (y/(1+y))
  let ql := down (x*x/(1+x*x))
  let vl := down (pl*(1-pl))
  let vh := up (ph*(1-ph))
  let ac := up (2*(n:ℚ)*min (ph-ql) (y*(1-x)/((1+x)*(1+x*x))))
  have hz0 : 0≤z := (show (0:ℝ)≤(zl:ℝ) by exact_mod_cast hl).trans hzl
  have hu0 : 0≤zu := by exact_mod_cast hz0.trans hzu
  have hx0 : 0≤x := pow_nonneg hl _
  have hy0 : 0≤y := pow_nonneg hu0 _
  have ht0 : 0≤t := pow_nonneg hz0 _
  have hxt : (x:ℝ)≤t := by
    dsimp [x,t]
    push_cast
    exact pow_le_pow_left₀ (by exact_mod_cast hl) hzl _
  have hty : t≤(y:ℝ) := by
    dsimp [y,t]
    push_cast
    exact pow_le_pow_left₀ hz0 hzu _
  have hy1 : y≤8/9 := by
    have hn : n≠0 := by dsimp [n]; positivity
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change zu^n≤8/9
    rw [hj,pow_succ]
    have hpow : zu^j≤1 := pow_le_one₀ hu0 (by linarith)
    calc
      _ ≤ 1*zu := mul_le_mul_of_nonneg_right hpow hu0
      _ ≤ _ := by simpa using hu
  have hx1 : (x:ℝ)≤1 := by
    have hyc := (Rat.cast_le (K:=ℝ)).mpr hy1
    push_cast at hyc
    have hy' : (y:ℝ)≤8/9 := hyc
    linarith only [hxt,hty,hy']
  have ht1 : t≤1 := by
    have hyc := (Rat.cast_le (K:=ℝ)).mpr hy1
    push_cast at hyc
    have hy' : (y:ℝ)≤8/9 := hyc
    linarith only [hty,hy']
  have hpl0 : 0≤pl := down_nonneg grid (by decide) _ (by positivity)
  have hpl : (pl:ℝ)≤bern t := by
    have hp : (pl:ℝ)≤bern (x:ℝ) := by
      unfold bern
      exact_mod_cast downAt_le grid (by decide) (x/(1+x))
    exact hp.trans (bern_mono (by exact_mod_cast hx0) hxt)
  have hph : bern t≤(ph:ℝ) := by
    have hp : bern (y:ℝ)≤(ph:ℝ) := by
      unfold bern
      exact_mod_cast le_upAt grid (by decide) (y/(1+y))
    exact (bern_mono ht0 hty).trans hp
  have hph0 : 0≤ph := by
    exact_mod_cast (show 0≤bern t by unfold bern; positivity).trans hph
  have hph1 : ph≤1/2 := by
    have hp : y/(1+y)≤(8:ℚ)/17 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ)<17)).2
      linarith only [hy1]
    have hround := up_le_add_inv (y/(1+y))
    change ph≤1/2
    have hround' : ph≤y/(1+y)+1/(grid:ℚ) := hround
    have hconst : (8:ℚ)/17+1/(grid:ℚ)≤1/2 := by norm_num [grid]
    linarith only [hp,hround',hconst]
  have hpl1 : pl≤1/2 := by
    have hpc := (Rat.cast_le (K:=ℝ)).mpr hph1
    have hr : (pl:ℝ)≤((1/2:ℚ):ℝ) := hpl.trans (hph.trans hpc)
    exact (Rat.cast_le (K:=ℝ)).mp hr
  have hvl : (vl:ℝ)≤bern t*(1-bern t) := by
    have hp : (vl:ℝ)≤(pl:ℝ)*(1-(pl:ℝ)) := by
      exact_mod_cast downAt_le grid (by decide) (pl*(1-pl))
    exact hp.trans (bern_var_mono hpl (bern_half ht0 ht1))
  have hvh : bern t*(1-bern t)≤(vh:ℝ) := by
    have hp : (ph:ℝ)*(1-(ph:ℝ))≤(vh:ℝ) := by
      exact_mod_cast le_upAt grid (by decide) (ph*(1-ph))
    exact (bern_var_mono hph (by
      have hpc := (Rat.cast_le (K:=ℝ)).mpr hph1
      push_cast at hpc
      exact hpc)).trans hp
  have hvh1 : vh≤1/2 := by
    have hsq : ph*(1-ph)≤1/4 := by nlinarith only [sq_nonneg (ph-1/2)]
    have hround : vh≤ph*(1-ph)+1/(grid:ℚ) := up_le_add_inv _
    have hc : (1:ℚ)/4+1/(grid:ℚ)≤1/2 := by norm_num [grid]
    linarith only [hsq,hround,hc]
  have hr : TerminalResidueMixture.actualRatio z i =
      1-2*bern t*(1-bern t) := by
    unfold TerminalResidueMixture.actualRatio LiteralDyadicPaths.tiltRatio
    rw [Nat.mul_comm 2 (2^i),pow_mul]
    change (1+t^2)/(1+t)^2=_
    unfold bern
    field_simp [show 1+t≠0 by positivity]; ring
  have hratio : Encl (rawRow zl zu i).ratio (TerminalResidueMixture.actualRatio z i) := by
    change Encl ⟨down (1-2*vh),up (1-2*vl)⟩ _
    rw [hr]
    refine ⟨down_nonneg grid (by decide) _ (by linarith), ?_, ?_⟩
    · have hb : (down (1-2*vh):ℝ)≤1-2*(vh:ℝ) := by
        exact_mod_cast downAt_le grid (by decide) (1-2*vh)
      linarith only [hb,hvh]
    · have hb : 1-2*(vl:ℝ)≤(up (1-2*vl):ℝ) := by
        exact_mod_cast le_upAt grid (by decide) (1-2*vl)
      linarith only [hb,hvl]
  have hql : (ql:ℝ)≤bern (t*t) := by
    have hp : (ql:ℝ)≤bern ((x:ℝ)*(x:ℝ)) := by
      unfold bern
      exact_mod_cast downAt_le grid (by decide) (x*x/(1+x*x))
    have hs : (x:ℝ)*(x:ℝ)≤t*t :=
      mul_le_mul hxt hxt (by exact_mod_cast hx0) ht0
    exact hp.trans (bern_mono (by positivity) hs)
  have hd0 : 0≤bern t-bern (t*t) := by
    rw [bern_diff ht0]
    positivity
  have hd1 : bern t-bern (t*t)≤(ph:ℝ)-(ql:ℝ) := by linarith only [hph,hql]
  have hd2 : bern t-bern (t*t)≤
      (y:ℝ)*(1-(x:ℝ))/((1+(x:ℝ))*(1+(x:ℝ)*(x:ℝ))) := by
    rw [bern_diff ht0]
    have hn : t*(1-t)≤(y:ℝ)*(1-(x:ℝ)) :=
      mul_le_mul hty (by linarith only [hxt]) (by linarith) (by exact_mod_cast hy0)
    have hden : (1+(x:ℝ))*(1+(x:ℝ)*(x:ℝ))≤(1+t)*(1+t*t) := by
      have hs : (x:ℝ)*(x:ℝ)≤t*t :=
        mul_le_mul hxt hxt (by exact_mod_cast hx0) ht0
      exact mul_le_mul (by linarith only [hxt]) (by linarith only [hs])
        (by positivity) (by positivity)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      _ ≤ ((y:ℝ)*(1-(x:ℝ)))*((1+(x:ℝ))*(1+(x:ℝ)*(x:ℝ))) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hmin : bern t-bern (t*t)≤
      min ((ph:ℝ)-(ql:ℝ))
        ((y:ℝ)*(1-(x:ℝ))/((1+(x:ℝ))*(1+(x:ℝ)*(x:ℝ)))) :=
    le_min hd1 hd2
  have hac : 2*(n:ℝ)*(bern t-bern (t*t))≤(ac:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmin (show 0≤2*(n:ℝ) by positivity)
    have h2 : ((2*(n:ℚ)*min (ph-ql) (y*(1-x)/((1+x)*(1+x*x))):ℚ):ℝ)≤
        (ac:ℝ) := by
      exact (Rat.cast_le (K:=ℝ)).mpr (le_upAt grid (by decide)
        (2*(n:ℚ)*min (ph-ql) (y*(1-x)/((1+x)*(1+x*x)))))
    push_cast at h2
    exact h1.trans h2
  have h0 : 0≤2*(n:ℝ)*(bern t-bern (t*t)) :=
    mul_nonneg (by positivity) hd0
  refine ⟨hratio, ?_, ?_, ?_⟩
  · change 0≤ac
    exact_mod_cast h0.trans hac
  · simpa only [n,t,pow_two,Nat.cast_pow,Nat.cast_ofNat] using h0
  · change 2*(2^i:ℝ)*(bern (z^(2^i:ℕ))-bern ((z^(2^i:ℕ))^2))≤(ac:ℝ)
    simpa only [n,t,pow_two,Nat.cast_pow,Nat.cast_ofNat] using hac

def realSuffix (rs : List Row) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((List.range rs.length).drop j).foldl
    (fun p i => p*r i ^ rad rs.length i) 1

/-- The actual suffix-ratio fold retains its interval enclosure. -/
theorem suffixRatio_sound (rs : List Row) (r : ℕ → ℝ)
    (hr : ∀ i, Encl (rs.getD i default).ratio (r i)) (j : ℕ) :
    Encl (suffixRatio rs j) (realSuffix rs r j) := by
  unfold suffixRatio realSuffix
  exact align_fold_same Encl _ _ _ _ _ encl_one
    (fun _ _ i h => encl_exactMul h (encl_pow (hr i) _))

end

#print axioms rawRow_sound
#print axioms suffixRatio_sound

end Swarm.BBFM7.TerminalIntervalDP
