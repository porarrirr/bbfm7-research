import Swarm.Contributions.BBFM7TerminalCumulativeSoundness

/-! The input row boxes and the literal suffix products used by the
unchanged terminal class evaluator. All enclosures hold on continuous
tilt intervals, not just rational sample points. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalPhysicalRows
open PositiveCarryReplay PositiveCarryResidue TerminalResidueMixture
open TerminalIntervalSoundness TerminalCumulativeSoundness

noncomputable section

lemma down_mono (x y : ℚ) (h : x≤y) : down x≤down y := by
  unfold down downAt
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ)≤grid))

lemma up_mono (x y : ℚ) (h : x≤y) : up x≤up y := by
  unfold up upAt
  exact neg_le_neg (down_mono (-y) (-x) (neg_le_neg h))

lemma up_half : up (1/2)=1/2 := by decide +kernel
lemma up_quarter : up (1/4)=1/4 := by decide +kernel

def pReal (x : ℝ) : ℝ := x/(1+x)
def bVar (p : ℝ) : ℝ := p*(1-p)

lemma p_mono (x y : ℝ) (hx : 0≤x) (hxy : x≤y) : pReal x≤pReal y := by
  unfold pReal
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith only [hxy]

lemma p_nonneg (x : ℝ) (hx : 0≤x) : 0≤pReal x :=
  div_nonneg hx (by linarith)

lemma p_half (x : ℝ) (hx : 0≤x) (hy : x≤1) : pReal x≤1/2 := by
  unfold pReal
  apply (div_le_iff₀ (by linarith)).2
  linarith

lemma var_mono (x y : ℝ) (hxy : x≤y) (hy : y≤1/2) :
    bVar x≤bVar y := by
  unfold bVar
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy)
    (show 0≤1-x-y by linarith)]

lemma gap_formula (x : ℝ) (hx : 0≤x) :
    pReal x-pReal (x*x)=x*(1-x)/((1+x)*(1+x*x)) := by
  unfold pReal
  field_simp [show 1+x≠0 by positivity,show 1+x*x≠0 by positivity]
  ring

/-- The physical local mean deficit per merged pair. -/
def physicalScore (z : ℝ) (i : ℕ) : ℝ :=
  2*(2^i:ℕ)*(pReal (z^(2^i))-pReal (z^(2^i)*z^(2^i)))

/-- Rational row bounds are valid for every real z in the closed cell.
The min in ac is safe because both of its branches are genuine upper
bounds. Rounding cannot cross the variance maximum 1/4. -/
theorem rawRow_sound (zl zu : ℚ) (z : ℝ) (i : ℕ)
    (hl0 : 0≤zl) (hl : (zl:ℝ)≤z) (hu : z≤(zu:ℝ)) (hu1 : zu≤1) :
    Encl (rawRow zl zu i).ratio (actualRatio z i) ∧
      0≤(rawRow zl zu i).ac ∧
      0≤physicalScore z i ∧ physicalScore z i≤((rawRow zl zu i).ac:ℝ) := by
  let n : ℕ := 2^i
  let x : ℚ := zl^n
  let y : ℚ := zu^n
  let t : ℝ := z^n
  let pl := down (x/(1+x))
  let ph := up (y/(1+y))
  let ql := down (x*x/(1+x*x))
  let vl := down (pl*(1-pl))
  let vh := up (ph*(1-ph))
  have hz0 : 0≤z := (by exact_mod_cast hl0 : (0:ℝ)≤(zl:ℝ)).trans hl
  have hz1 : z≤1 := hu.trans (by exact_mod_cast hu1)
  have hzu0 : 0≤zu := by exact_mod_cast hz0.trans hu
  have hx0 : 0≤x := pow_nonneg hl0 _
  have hy0 : 0≤y := pow_nonneg hzu0 _
  have ht0 : 0≤t := pow_nonneg hz0 _
  have hxt : (x:ℝ)≤t := by
    dsimp [x,t]
    push_cast
    exact pow_le_pow_left₀ (by exact_mod_cast hl0) hl n
  have hty : t≤(y:ℝ) := by
    dsimp [t,y]
    push_cast
    exact pow_le_pow_left₀ hz0 hu n
  have hy1 : y≤1 := by
    dsimp [y]
    exact pow_le_one₀ hzu0 hu1
  have ht1 : t≤1 := hty.trans (by exact_mod_cast hy1)
  have hpl0 : 0≤pl := downAt_nonneg grid (by decide) _ (by positivity)
  have hpl : (pl:ℝ)≤pReal t := by
    have hr : (pl:ℝ)≤pReal (x:ℝ) := by
      dsimp [pl,pReal]
      exact_mod_cast downAt_le grid (by decide) (x/(1+x))
    exact hr.trans (p_mono _ _ (by exact_mod_cast hx0) hxt)
  have hph : pReal t≤(ph:ℝ) := by
    have hr : pReal (y:ℝ)≤(ph:ℝ) := by
      dsimp [ph,pReal]
      exact_mod_cast le_upAt grid (by decide) (y/(1+y))
    exact (p_mono _ _ ht0 hty).trans hr
  have hph1 : ph≤1/2 := by
    have hyh : y/(1+y)≤1/2 := by
      have hh := p_half (y:ℝ) (by exact_mod_cast hy0) (by exact_mod_cast hy1)
      exact_mod_cast hh
    exact (up_mono _ _ hyh).trans (by rw [up_half])
  have hph0 : 0≤ph := by exact_mod_cast (p_nonneg t ht0).trans hph
  have hpl1 : pl≤1/2 := by exact_mod_cast hpl.trans (p_half t ht0 ht1)
  have hql : (ql:ℝ)≤pReal (t*t) := by
    have hr : (ql:ℝ)≤pReal ((x:ℝ)*(x:ℝ)) := by
      dsimp [ql,pReal]
      exact_mod_cast downAt_le grid (by decide) (x*x/(1+x*x))
    exact hr.trans (p_mono _ _ (mul_nonneg (by exact_mod_cast hx0) (by exact_mod_cast hx0))
      (mul_le_mul hxt hxt (by exact_mod_cast hx0) ht0))
  have hvl : (vl:ℝ)≤bVar (pReal t) := by
    have h0 : (vl:ℝ)≤bVar (pl:ℝ) := by
      dsimp [vl,bVar]
      exact_mod_cast downAt_le grid (by decide) (pl*(1-pl))
    exact h0.trans (var_mono _ _ hpl (p_half t ht0 ht1))
  have hvh : bVar (pReal t)≤(vh:ℝ) := by
    have h0 : bVar (ph:ℝ)≤(vh:ℝ) := by
      dsimp [vh,bVar]
      exact_mod_cast le_upAt grid (by decide) (ph*(1-ph))
    exact (var_mono _ _ hph (by exact_mod_cast hph1)).trans h0
  have hvh1 : vh≤1/4 := by
    have hh : ph*(1-ph)≤1/4 := by nlinarith [sq_nonneg (ph-1/2)]
    exact (up_mono _ _ hh).trans (by rw [up_quarter])
  have hrho : actualRatio z i=1-2*bVar (pReal t) := by
    unfold actualRatio LiteralDyadicPaths.tiltRatio bVar pReal
    change (1+z^(2*n))/(1+z^n)^2=_
    rw [pow_mul,show z^2^n=(z^n)^2 by rw [← pow_mul,Nat.mul_comm n 2,pow_mul]]
    change (1+t^2)/(1+t)^2=_
    field_simp [show 1+t≠0 by positivity]
    ring
  have hratio : Encl ⟨down (1-2*vh),up (1-2*vl)⟩ (actualRatio z i) := by
    refine ⟨downAt_nonneg grid (by decide) _ (by linarith),?_,?_⟩
    · rw [hrho]
      have hh : ((down (1-2*vh):ℚ):ℝ)≤(1-2*vh:ℚ) := by
        exact_mod_cast downAt_le grid (by decide) (1-2*vh)
      push_cast at hh
      linarith only [hh,hvh]
    · rw [hrho]
      have hh : ((1-2*vl:ℚ):ℝ)≤(up (1-2*vl):ℝ) := by
        exact_mod_cast le_upAt grid (by decide) (1-2*vl)
      push_cast at hh
      linarith only [hh,hvl]
  have hgap : 0≤pReal t-pReal (t*t) := by
    rw [gap_formula t ht0]
    exact div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (by positivity)
  have h1 : pReal t-pReal (t*t)≤((ph-ql:ℚ):ℝ) := by
    push_cast
    linarith only [hph,hql]
  have h2 : pReal t-pReal (t*t)≤((y*(1-x)/((1+x)*(1+x*x)):ℚ):ℝ) := by
    rw [gap_formula t ht0]
    push_cast
    have hxR : (0:ℝ)≤(x:ℝ) := by exact_mod_cast hx0
    have hyR : (0:ℝ)≤(y:ℝ) := by exact_mod_cast hy0
    have hxt1 : (x:ℝ)≤1 := hxt.trans ht1
    have hn : t*(1-t)≤(y:ℝ)*(1-(x:ℝ)) :=
      mul_le_mul hty (sub_le_sub_left hxt 1) (sub_nonneg.mpr ht1) hyR
    have hd : (1+(x:ℝ))*(1+(x:ℝ)*(x:ℝ))≤(1+t)*(1+t*t) := by
      apply mul_le_mul
      · linarith only [hxt]
      · have hh := mul_le_mul hxt hxt hxR ht0
        linarith only [hh]
      · positivity
      · positivity
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
      (mul_le_mul_of_nonneg_left hd (mul_nonneg hyR (sub_nonneg.mpr hxt1)))
  let a := up (2*(n:ℚ)*min (ph-ql) (y*(1-x)/((1+x)*(1+x*x))))
  have hmin : pReal t-pReal (t*t)≤
      (min (ph-ql) (y*(1-x)/((1+x)*(1+x*x))):ℝ) := by
    rw [Rat.cast_min]
    exact le_min h1 h2
  have hac : physicalScore z i≤(a:ℝ) := by
    have hh : ((2*(n:ℚ)*min (ph-ql) (y*(1-x)/((1+x)*(1+x*x))):ℚ):ℝ)≤(a:ℝ) := by
      exact_mod_cast le_upAt grid (by decide) _
    exact (by
      unfold physicalScore
      change 2*(n:ℝ)*(pReal t-pReal (t*t))≤_
      push_cast
      exact mul_le_mul_of_nonneg_left hmin (by positivity)).trans hh
  have hphysical : 0≤physicalScore z i := by
    unfold physicalScore
    exact mul_nonneg (by positivity) hgap
  have ha0 : 0≤a := by exact_mod_cast hphysical.trans hac
  exact ⟨hratio,ha0,hphysical,hac⟩

/-- A fold of positive boxes encloses the corresponding finite product. -/
lemma fold_product (xs : List ℕ) (b : ℕ → Box) (r : ℕ → ℝ) (a : Box) (v : ℝ)
    (ha : Encl a v) (h : ∀ i∈xs,Encl (b i) (r i)) :
    Encl (xs.foldl (fun p i => exactMul p (b i)) a)
      (v*(xs.map r).prod) := by
  induction xs generalizing a v with
  | nil => simpa using ha
  | cons i xs ih =>
    simpa only [List.foldl_cons,List.map_cons,List.prod_cons,mul_assoc] using
      ih (exactMul a (b i)) (v*r i) (exact_mul_encl _ _ _ _ ha (h i (by simp)))
        (fun j hj => h j (by simp [hj]))

lemma fold_sum (xs : List ℕ) (f : ℕ → ℚ) (a : ℚ) :
    xs.foldl (fun p i => p+f i) a=a+(xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih => simp [ih,add_assoc]

lemma suffix_list_set (n j : ℕ) :
    ((List.range n).drop j).toFinset=(range n).filter (fun i => j≤i) := by
  ext i
  rw [List.mem_toFinset,List.range_eq_range',List.drop_range']
  simp only [Nat.mul_one,Nat.zero_add,List.mem_range'_1,mem_filter,mem_range]
  omega

lemma suffix_list_nodup (n j : ℕ) : ((List.range n).drop j).Nodup :=
  (List.nodup_range _).drop _

theorem suffix_input_sound (rs : List Row) (h : ℕ) (hn : rs.length=h+1)
    (r : ℕ → ℝ) (hr : ∀ i≤h,Encl (rs.getD i default).ratio (r i))
    (hB : ∀ i≤h,0≤(rs.getD i default).ac) (j : ℕ) :
    Encl (PositiveCarryReplay.suffixRatio rs j) (PositiveCarryResidue.suffixRatio h r j) ∧
      0≤PositiveCarryReplay.suffixScore rs j ∧
      (PositiveCarryReplay.suffixScore rs j:ℝ)=
        PositiveCarryResidue.suffixScore h (ratPrefix rs) j := by
  let xs := (List.range rs.length).drop j
  have hset : xs.toFinset=(range (h+1)).filter (fun i => j≤i) := by
    dsimp [xs]
    rw [suffix_list_set,hn]
  have hnodup : xs.Nodup := suffix_list_nodup _ _
  have hx (i : ℕ) (hi : i∈xs) : i≤h := by
    have hh := List.mem_toFinset.mpr hi
    rw [hset] at hh
    have hh' := mem_range.mp (mem_filter.mp hh).1
    omega
  have hp := fold_product xs
    (fun i => bpow (rs.getD i default).ratio (rad rs.length i))
    (fun i => r i^radix h i) bone 1 one_encl (fun i hi => by
      have he : rad rs.length i=radix h i := by simp [rad,radix,hn]
      rw [he]
      exact pow_encl _ _ (hr i (hx i hi)) _)
  have hprod : (xs.map (fun i => r i^radix h i)).prod=
      PositiveCarryResidue.suffixRatio h r j := by
    unfold PositiveCarryResidue.suffixRatio
    rw [← hset,List.prod_toFinset _ hnodup]
  have hs : (PositiveCarryReplay.suffixScore rs j:ℝ)=
      PositiveCarryResidue.suffixScore h (ratPrefix rs) j := by
    unfold PositiveCarryReplay.suffixScore sumQ
    change (((xs.map (fun i => (rs.getD i default).ac*(rad rs.length i:ℚ))).foldl
      (·+·) 0:ℚ):ℝ)=_
    have hfold : ((xs.map (fun i => (rs.getD i default).ac*(rad rs.length i:ℚ))).foldl
      (·+·) 0)=
      (xs.map (fun i => (rs.getD i default).ac*(rad rs.length i:ℚ))).sum := by
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons,List.foldl_cons,zero_add,List.sum_cons]
        -- Fold with a nonzero accumulator follows from fold_sum.
        rw [List.foldl_map,fold_sum]
    rw [hfold]
    have hsum : (xs.map (fun i => (rs.getD i default).ac*(rad rs.length i:ℚ))).sum=
        ∑ i∈xs.toFinset,(rs.getD i default).ac*(rad rs.length i:ℚ) :=
      (List.sum_toFinset _ hnodup).symm
    rw [hsum,hset]
    unfold PositiveCarryResidue.suffixScore ratPrefix
    push_cast
    apply sum_congr rfl
    intro i _
    simp [rad,radix,hn]
  refine ⟨?_,?_,hs⟩
  · simpa only [PositiveCarryReplay.suffixRatio,xs,one_mul,hprod] using hp
  · rw [← Rat.cast_nonneg,hs]
    unfold PositiveCarryResidue.suffixScore
    apply sum_nonneg
    intro i hi
    have hh := mem_range.mp (mem_filter.mp hi).1
    exact mul_nonneg (by exact_mod_cast hB i (by omega)) (by positivity)

end

#print axioms rawRow_sound
#print axioms suffix_input_sound
end Swarm.BBFM7.TerminalPhysicalRows
