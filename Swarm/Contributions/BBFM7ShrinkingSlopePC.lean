import Swarm.Contributions.BBFM7ReflectedSlope

open Finset BinaryResearch

namespace Swarm.BBFM7.ReflectedSlope

/-- One-sided finite potential estimate for a decreasing PC sequence.
The sum need not reach the end of the positive support. -/
theorem descending_budget (p : ℤ) (f : ℤ → ℤ)
    (hp : 1 ≤ p) (hn : ∀ z, 0 ≤ f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (x : ℤ) (n : ℕ) (hd : f (x+1) < f x) :
    (p+1)*(f x-f (x+1))*segment f (x+1) n ≤ p*f x*f (x+1) := by
  induction n generalizing x with
  | zero =>
    rw [segment_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (by omega : 0 ≤ p) (hn x)) (hn (x+1))
  | succ n ih =>
    by_cases hb : f (x+1)=0
    · have hx : 0<f x := by omega
      have hz (i : ℕ) : f (x+1+i)=0 := by
        have h := hc x (x+i) (by omega)
        rw [show x+(i:ℤ)+1=x+1+i by ring,hb,zero_mul] at h
        have h' : f x*f (x+1+i) ≤ f x*0 := by simpa using h
        exact le_antisymm (le_of_mul_le_mul_left h' hx) (hn _)
      have hseg : segment f (x+1) (n+1)=0 := by
        apply sum_eq_zero
        intro i hi
        exact hz i
      simp [hseg,hb]
    · have hbpos : 0<f (x+1) := lt_of_le_of_ne (hn _) (Ne.symm hb)
      have hbc : f (x+2)<f (x+1) := by
        have h := hc x (x+1) (by omega)
        rw [show x+1+1=x+2 by ring] at h
        by_contra! hbad
        have h₁ := mul_nonneg (hn x) (sub_nonneg.mpr hbad)
        have h₂ := mul_pos (sub_pos.mpr hd) hbpos
        nlinarith only [h,h₁,h₂]
      have he : x+1+1=x+2 := by ring
      have hi := ih (x+1) (by simpa only [he] using hbc)
      rw [he] at hi
      have hi' := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hd.le)
      have hlocal := hpc (x+1)
      rw [show x+1-1=x by ring,he] at hlocal
      unfold PowerConcaveAt at hlocal
      have hloc' := mul_nonneg (hn (x+1)) (sub_nonneg.mpr hlocal)
      apply (mul_le_mul_iff_right₀ (sub_pos.mpr hbc)).mp
      rw [segment_left,he]
      nlinarith only [hi',hloc']

lemma cross_reverse (f : ℤ → ℤ) (hc : Cross f) : Cross (fun z => f (-z)) := by
  intro i j hij
  have h := hc (-j-1) (-i-1) (by omega)
  simpa only [show -j-1+1=-j by ring,show -i-1+1=-i by ring,
    show -(j+1)=-j-1 by ring,show -(i+1)=-i-1 by ring,mul_comm] using h

lemma pc_reverse_sequence (p : ℤ) (f : ℤ → ℤ)
    (hc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1))) :
    ∀ z, PowerConcaveAt p (f (-(z-1))) (f (-z)) (f (-(z+1))) := by
  intro z
  have h := hc (-z)
  rw [show -(z-1)=-z+1 by ring,show -(z+1)=-z-1 by ring]
  unfold PowerConcaveAt at *
  nlinarith only [h]

lemma reversed_segment (f : ℤ → ℤ) (x : ℤ) (n : ℕ) :
    segment (fun z => f (-z)) (-x-n+1) n=segment f x n := by
  simpa only [zero_sub,neg_neg] using segment_reflect f 0 (-x) n

/-- A two-sided deletion is controlled by the potentially adverse endpoint.
The other endpoint need not have a quantitative curvature bound. -/
theorem shrinking_pc_of_one_sided (p W a b c d : ℤ) (hp : 1≤p)
    (hW : 0≤W) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hside : b≤d) (hbudget : (p+1)*W*(a-c)≤p*a*c) :
    PowerConcaveAt (p+1) (W+a+b) W (W-c-d) := by
  have hside' := mul_nonneg (mul_nonneg (show 0≤p+1 by omega) hW) (sub_nonneg.mpr hside)
  have hp0 : 0≤p := by omega
  have h₁ : 0≤p*a*d := by positivity
  have h₂ : 0≤p*b*c := by positivity
  have h₃ : 0≤p*b*d := by positivity
  unfold PowerConcaveAt
  nlinarith only [hbudget,hside',h₁,h₂,h₃]

/-- Quantitative PC is preserved with cost one on the shrinking part of a
reflected uniform window. Unlike ordinary uniform closure, both ends are
deleted simultaneously. -/
theorem shrinking_pc (p : ℤ) (f : ℤ → ℤ)
    (hp : 1≤p) (hn : ∀ z, 0≤f z) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt p (f (z-1)) (f z) (f (z+1)))
    (x : ℤ) (n : ℕ) :
    PowerConcaveAt (p+1) (segment f x (n+4)) (segment f (x+1) (n+2))
      (segment f (x+2) n) := by
  let W := segment f (x+1) (n+2)
  let a := f x
  let b := f (x+n+3)
  let c := f (x+1)
  let d := f (x+n+2)
  have hW : 0≤W := segment_nonneg f hn _ _
  have ha : 0≤a := hn _
  have hb : 0≤b := hn _
  have hcn : 0≤c := hn _
  have hd : 0≤d := hn _
  have hA : segment f x (n+4)=W+a+b := by
    dsimp only [W,a,b]
    rw [show n+4=(n+3)+1 by omega,segment_right,segment_left]
    push_cast
    ring_nf
  have hC : segment f (x+2) n=W-c-d := by
    dsimp only [W,c,d]
    rw [show n+2=(n+1)+1 by omega,segment_right,segment_left]
    push_cast
    ring_nf
  have hcross : a*b≤c*d := by
    dsimp [a,b,c,d]
    have h := hc x (x+n+2) (by omega)
    simpa only [show x+(n:ℤ)+2+1=x+n+3 by ring] using h
  rw [hA,hC]
  change PowerConcaveAt (p+1) (W+a+b) W (W-c-d)
  by_cases hbd : b≤d
  · have hbudget : (p+1)*W*(a-c)≤p*a*c := by
      by_cases hac : c<a
      · have h := descending_budget p f hp hn hc hpc x (n+2) hac
        dsimp only [a,c,W]
        nlinarith only [h]
      · have h₁ : 0≤p*a*c := by positivity
        have h₂ := mul_nonneg (mul_nonneg (show 0≤p+1 by omega) hW)
          (show 0≤c-a by omega)
        nlinarith only [h₁,h₂]
    exact shrinking_pc_of_one_sided _ _ _ _ _ _ hp hW ha hb hcn hd hbd hbudget
  · have hac : a≤c := by
      by_contra! he
      have h₁ := mul_pos (sub_pos.mpr he) (show 0<b by omega)
      have h₂ := mul_nonneg hcn (show 0≤b-d by omega)
      nlinarith only [hcross,h₁,h₂]
    have hdec : (fun z : ℤ => f (-z)) (-(x+(n:ℤ)+3)+1) <
        (fun z : ℤ => f (-z)) (-(x+(n:ℤ)+3)) := by
      dsimp
      rw [show -(-(x+(n:ℤ)+3)+1)=x+n+2 by ring,neg_neg]
      exact lt_of_not_ge hbd
    have h := descending_budget p (fun z : ℤ => f (-z)) hp
      (fun z => hn _) (cross_reverse f hc) (pc_reverse_sequence p f hpc)
      (-(x+(n:ℤ)+3)) (n+2) hdec
    have harg : -(x+(n:ℤ)+3)+1=-(x+1)-((n+2:ℕ):ℤ)+1 := by omega
    rw [harg,reversed_segment] at h
    simp only [neg_neg,show -(-(x+1)-((n+2:ℕ):ℤ)+1)=x+n+2 by omega] at h
    have hbudget : (p+1)*W*(b-d)≤p*b*d := by
      dsimp only [W,b,d]
      nlinarith only [h]
    have he := shrinking_pc_of_one_sided p W b a d c hp hW hb ha hd hcn hac hbudget
    rw [show W+b+a=W+a+b by ring,show W-d-c=W-c-d by ring] at he
    exact he

end Swarm.BBFM7.ReflectedSlope
