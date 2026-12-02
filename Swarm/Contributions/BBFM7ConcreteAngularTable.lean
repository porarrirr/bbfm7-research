import Swarm.Contributions.BBFM7LiteralTableMoments
import Swarm.Contributions.BBFM7SlabSourceBounds

/-! Exact transport of the *literal* filtered group list in #422 to
the actual physical levels of #427. The first nine relative rows are
not used in angular damping, so all retained rows exist even when
the pivot is only three. The two normalizations of amin are kept
separate: rounding a full coefficient is not twice rounding its half. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ConcreteAngularTable

open ReferenceVariance RetainedFourier RetainedFourier.GoodPath
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments OuterUnconditionalCurvature
open DirectedScalarReplay LiteralRowTransport LiteralTableMoments
open SlabSourceBounds

noncomputable section

structure Cell where
  a : ℚ
  b : ℚ
  N : ℚ
  m : ℕ
  pivot : ℕ
  lam : ℝ
  u : ℝ

def rows (c : Cell) := (List.range 19).map (row c.a c.b)
def count (c : Cell) : ℝ := (c.m:ℝ)*c.lam
def dep (c : Cell) := Nat.log 2 c.m+1
def vu (c : Cell) := VupperTable c.a c.b

structure CellOK (c : Cell) : Prop where
  apos : 0<c.a
  bmax : c.b≤1
  alo : (c.a:ℝ)≤c.u
  bhi : c.u≤(c.b:ℝ)
  lpos : 0<c.lam
  pivmin : 3≤c.pivot
  piv : c.lam*(2:ℝ)^c.pivot=c.u
  ulo : 1/2≤c.u
  uhi : c.u≤1
  Nmin : 128≤c.N
  Nlo : (c.N:ℝ)≤count c

def beta (B : Option ℚ) : ℚ := B.getD 0

/-- Verbatim body of the filterMap in DirectedScalarReplay.groups. -/
def pick (B : Option ℚ) (r : Row) : Option Group :=
  if r.j<9 then none else
    match B with
    | none => some ⟨r,down (2*r.vl),down (4*r.v2l)⟩
    | some b =>
      if b*r.tu>2 then none else
        let y := b*r.tu/2
        let y2 := y*y
        let y4 := y2*y2
        let y6 := y4*y2
        let s1 := 1-y2/6+y4/120-y6/5040
        let s2 := 1-4*y2/6+16*y4/120-64*y6/5040
        some ⟨r,down (2*r.vl*s1^2),
          down (4*r.v2l*s2^2)⟩

lemma groups_eq (c : Cell) (B : Option ℚ) :
    groups (rows c) B=(rows c).filterMap (pick B) := by
  unfold groups
  apply List.filterMap_congr
  intro x _
  cases B <;> rfl

lemma pick_data (B : Option ℚ) (r : Row) (x : Group)
    (h : pick B r=some x) :
    x.row=r ∧ 9≤r.j ∧ beta B*r.tu≤2 ∧
    x.o=down (2*r.vl*(sinc (beta B*r.tu/2))^2) ∧
    x.g=down (4*r.v2l*(sinc (beta B*r.tu))^2) := by
  by_cases hj : r.j<9
  · simp [pick,hj] at h
  cases B with
  | none =>
    simp only [pick,ite_eq_right hj,Option.some.injEq] at h
    subst x
    simp [beta,sinc,show 9≤r.j by omega]
  | some b =>
    by_cases hb : b*r.tu>2
    · simp [pick,hj,hb] at h
    simp only [pick,ite_eq_right hj,ite_eq_right hb,Option.some.injEq] at h
    subst x
    refine ⟨rfl, by omega, le_of_not_gt hb, ?_, ?_⟩
    · apply congrArg down
      unfold beta sinc
      simp only [Option.getD_some]
      ring
    · apply congrArg down
      unfold beta sinc
      simp only [Option.getD_some]
      ring

lemma sinc_cast (x : ℚ) : (sinc x:ℝ)=sinc7 (x:ℝ) := by
  unfold sinc sinc7
  push_cast
  ring

def physical (c : Cell) (B : Option ℚ) (i : ℕ) : Option Group :=
  if c.pivot-3 ≤ i ∧ i < c.pivot+7 then
    pick B (row c.a c.b (9+(i-(c.pivot-3))))
  else none

def o (c : Cell) (B : Option ℚ) (i : ℕ) : ℝ :=
  match physical c B i with | none => 0 | some x => (x.o:ℝ)

def g (c : Cell) (B : Option ℚ) (i : ℕ) : ℝ :=
  match physical c B i with | none => 0 | some x => (x.g:ℝ)

lemma phys_at (c : Cell) (hc : CellOK c) (B : Option ℚ) (j : ℕ) (hj : j<10) :
    physical c B (c.pivot-3+j)=pick B (row c.a c.b (9+j)) := by
  unfold physical
  rw [ite_eq_left ⟨by omega,by have := hc.pivmin; omega⟩]
  rw [show c.pivot-3+j-(c.pivot-3)=j by omega]

lemma dep_ge (c : Cell) (hc : CellOK c) : c.pivot+7≤dep c := by
  have hN : (128:ℝ)≤c.N := by exact_mod_cast hc.Nmin
  exact pivot_depth c.m c.pivot c.lam c.u hc.lpos (hN.trans hc.Nlo) hc.piv hc.uhi

lemma Npos (c : Cell) (hc : CellOK c) : (0:ℝ)<c.N := by
  have h : (128:ℝ)≤c.N := by exact_mod_cast hc.Nmin
  linarith

lemma count_pos (c : Cell) (hc : CellOK c) : 0<count c :=
  (Npos c hc).trans_le hc.Nlo

lemma row_info (c : Cell) (hc : CellOK c) (j : ℕ) (hj : j<10) :
    let i := c.pivot-3+j
    let r := row c.a c.b (9+j)
    RowSound r (c.lam*(2:ℝ)^i) ∧ 0<r.tl ∧ (r.tu:ℝ)≤64 := by
  let i := c.pivot-3+j
  let r := row c.a c.b (9+j)
  have he := pivot_layer_eq c.lam c.u c.pivot i hc.piv (by
    dsimp [i]
    have := hc.pivmin
    omega)
  rw [show i+12-c.pivot=9+j by dsimp [i]; have := hc.pivmin; omega] at he
  have hr := row_sound c.a c.b c.u (9+j) hc.apos.le hc.alo hc.bhi
  rw [← he] at hr
  have htl : 0<r.tl := by
    change 0<c.a*((2:ℚ)^(9+j)/4096)
    have := hc.apos
    positivity
  have htu : (r.tu:ℝ)≤64 := by
    change ((c.b*((2:ℚ)^(9+j)/4096):ℚ):ℝ)≤64
    push_cast
    have hb : (c.b:ℝ)≤1 := by exact_mod_cast hc.bmax
    have hp : (2:ℝ)^(9+j)≤(2:ℝ)^18 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hh := mul_le_mul_of_nonneg_right hb
      (show 0≤(2:ℝ)^(9+j)/4096 by positivity)
    norm_num at hp
    linarith only [hh,hp]
  exact ⟨hr,htl,htu⟩

/-- Every selected group uses the correct real logistic probabilities
and one-sided sinc values. Nonselected rows are exactly zero. -/
lemma picked_coeffs (c : Cell) (hc : CellOK c) (B : Option ℚ)
    (hB : 0≤beta B) (j : ℕ) (hj : j<10) (x : Group)
    (hx : pick B (row c.a c.b (9+j))=some x) :
    let i := c.pivot-3+j
    0≤x.o ∧ 0≤x.g ∧
      (x.o:ℝ)≤original c.lam (beta B:ℝ) i ∧
      (x.g:ℝ)≤merged c.lam (beta B:ℝ) i := by
  let i := c.pivot-3+j
  let r := row c.a c.b (9+j)
  let t := c.lam*(2:ℝ)^i
  let b := (beta B:ℝ)
  obtain ⟨hr,htl,htu⟩ := row_info c hc j hj
  obtain ⟨hxr,_,hcut,ho,hg⟩ := pick_data B r x hx
  have ht : 0<t := by dsimp [t]; have := hc.lpos; positivity
  have hb : 0≤b := by dsimp [b]; exact_mod_cast hB
  have hcutR : b*(r.tu:ℝ)≤2 := by dsimp [b]; exact_mod_cast hcut
  have hle := mul_le_mul_of_nonneg_left hr.le_tu hb
  have hbt : 0≤b*t := mul_nonneg hb ht.le
  have hbt2 : b*t≤2 := hle.trans hcutR
  have hso := sinc7_antitone (show 0≤b*t/2 by positivity)
    (show b*t/2≤b*(r.tu:ℝ)/2 by linarith only [hle])
    (show b*(r.tu:ℝ)/2≤2 by linarith only [hcutR])
  have hsg := sinc7_antitone hbt hle hcutR
  have hso0 := sinc7_nonneg (b*(r.tu:ℝ)/2)
    (by have h := ht.le.trans hr.le_tu; positivity) (by linarith only [hcutR])
  have hsg0 := sinc7_nonneg (b*(r.tu:ℝ))
    (by have h := ht.le.trans hr.le_tu; positivity) hcutR
  have hso2 := pow_le_pow_left₀ hso0 hso 2
  have hsg2 := pow_le_pow_left₀ hsg0 hsg 2
  have ho0 : 0≤x.o := by rw [ho]; exact down_nonneg' _ (by have := hr.vl_nonneg; positivity)
  have hg0 : 0≤x.g := by rw [hg]; exact down_nonneg' _ (by have := hr.v2l_nonneg; positivity)
  have hO : (x.o:ℝ)≤2*v t*(sinc7 (b*t/2))^2 := by
    rw [ho]
    apply le_trans (rd _) _
    push_cast [sinc_cast]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hr.vl_le (by norm_num)) hso2
      (sq_nonneg _) (mul_nonneg (by norm_num) (v_nonneg _ ht.le))
  have hG : (x.g:ℝ)≤4*v (2*t)*(sinc7 (b*t))^2 := by
    rw [hg]
    apply le_trans (rd _) _
    push_cast [sinc_cast]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hr.v2l_le (by norm_num)) hsg2
      (sq_nonneg _) (mul_nonneg (by norm_num) (v_nonneg _ (by positivity)))
  refine ⟨ho0,hg0,?_,?_⟩
  · unfold original
    rw [ite_eq_left (show b*c.lam*(2:ℝ)^i≤2 by dsimp [t] at hbt2; nlinarith only [hbt2]),
      (tilt_probability i c.lam).1]
    change (x.o:ℝ)≤2*v t*(sinc7 (b*c.lam*(2:ℝ)^i/2))^2
    rw [show b*c.lam*(2:ℝ)^i=b*t by dsimp [t]; ring]
    exact hO
  · unfold merged
    rw [ite_eq_left (show b*c.lam*(2:ℝ)^i≤2 by dsimp [t] at hbt2; nlinarith only [hbt2]),
      (tilt_probability i c.lam).2]
    change (x.g:ℝ)≤4*v (2*t)*(sinc7 (b*c.lam*(2:ℝ)^i))^2
    rw [show b*c.lam*(2:ℝ)^i=b*t by dsimp [t]; ring]
    exact hG

lemma all_coeffs (c : Cell) (hc : CellOK c) (B : Option ℚ)
    (hB : 0≤beta B) (i : ℕ) :
    0≤o c B i ∧ 0≤g c B i ∧
      o c B i≤original c.lam (beta B:ℝ) i ∧
      g c B i≤merged c.lam (beta B:ℝ) i := by
  have hnon : 0≤original c.lam (beta B:ℝ) i ∧
      0≤merged c.lam (beta B:ℝ) i := by
    have hlt := hc.lpos
    unfold original merged
    rw [(tilt_probability i c.lam).1,(tilt_probability i c.lam).2]
    constructor <;> split_ifs <;> first
      | exact le_rfl
      | exact mul_nonneg (mul_nonneg (by norm_num) (v_nonneg _ (by positivity))) (sq_nonneg _)
  cases h : physical c B i with
  | none => simpa [o,g,h] using hnon
  | some x =>
    have hphys := h
    unfold physical at h
    split_ifs at h with hi
    · let j := i-(c.pivot-3)
      have hj : j<10 := by dsimp [j]; have := hc.pivmin; omega
      have he : c.pivot-3+j=i := by dsimp [j]; omega
      have hh := picked_coeffs c hc B hB j hj x h
      dsimp only at hh
      rw [he] at hh
      simpa [o,g,hphys] using (show 0≤(x.o:ℝ) ∧ 0≤(x.g:ℝ) ∧
        (x.o:ℝ)≤original c.lam (beta B:ℝ) i ∧
        (x.g:ℝ)≤merged c.lam (beta B:ℝ) i from
        ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2.1,hh.2.2.1,hh.2.2.2⟩)

/-- Physical floor, with N the actual count and N0 the left cell
endpoint. No replacement of floor(m/2^i) by m/2^i is made. -/
lemma floor_payment (c : Cell) (hc : CellOK c) (j : ℕ) (hj : j<10) :
    let i := c.pivot-3+j
    let r := row c.a c.b (9+j)
    count c*((r.tl:ℝ)*(1-(r.tu:ℝ)/(c.N:ℝ))) ≤
      c.lam^2*(levelRow i c.m:ℝ)*((2:ℝ)^i)^2 := by
  let i := c.pivot-3+j
  let r := row c.a c.b (9+j)
  let t := c.lam*(2:ℝ)^i
  let n := count c
  obtain ⟨hr,htl,htu⟩ := row_info c hc j hj
  have ht : 0<t := by dsimp [t]; have := hc.lpos; positivity
  have hN := Npos c hc
  have hn := count_pos c hc
  have hN128 : (128:ℝ)≤c.N := by exact_mod_cast hc.Nmin
  have htuN : (r.tu:ℝ)≤c.N := by linarith only [htu,hN128]
  have hf : 0≤1-(r.tu:ℝ)/(c.N:ℝ) :=
    sub_nonneg.mpr ((div_le_one hN).2 htuN)
  have htu0 : 0≤(r.tu:ℝ) := ht.le.trans hr.le_tu
  have h1 := mul_le_mul_of_nonneg_right hc.Nlo (div_nonneg htu0 hN.le)
  have he : (c.N:ℝ)*((r.tu:ℝ)/(c.N:ℝ))=(r.tu:ℝ) := by field_simp
  have h2 : n*(1-(r.tu:ℝ)/(c.N:ℝ))≤n-t := by
    nlinarith only [h1,he,hr.le_tu]
  have h3 : n*(1-(r.tu:ℝ)/(c.N:ℝ))≤(levelRow i c.m:ℝ)*t :=
    h2.trans (capacity_bounds c.m i c.lam hc.lpos).1
  have h4 := mul_le_mul_of_nonneg_right hr.tl_le (mul_nonneg hn.le hf)
  have h5 := mul_le_mul_of_nonneg_left h3 ht.le
  change n*((r.tl:ℝ)*(1-(r.tu:ℝ)/(c.N:ℝ)))≤_
  calc
    _ ≤ (levelRow i c.m:ℝ)*t^2 := by nlinarith only [h4,h5]
    _ = _ := by dsimp [t]; ring

def term (c : Cell) (delta : ℚ) (x : Group) : ℚ :=
  down (x.row.tl*min x.o x.g*(1-x.row.tu/c.N)/delta)

def raw (c : Cell) (B : Option ℚ) (delta : ℚ) : ℚ :=
  sumQ ((groups (rows c) B).map (term c delta))

def atTerm (c : Cell) (B : Option ℚ) (delta : ℚ) (j : ℕ) : ℚ :=
  match pick B (row c.a c.b j) with | none => 0 | some x => term c delta x

private lemma sum_filterMap {α γ : Type*} (xs : List α)
    (f : α→Option γ) (h : γ→ℚ) :
    sumQ ((xs.filterMap f).map h)=
      sumQ (xs.map (fun x => match f x with | none => 0 | some y => h y)) := by
  rw [sumQ_eq,sumQ_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : f x <;> simp [List.filterMap,he,ih]

lemma raw_eq (c : Cell) (B : Option ℚ) (delta : ℚ) :
    (raw c B delta:ℝ)=∑ j ∈ range 10,(atTerm c B delta (9+j):ℝ) := by
  unfold raw
  rw [groups_eq,sum_filterMap]
  rw [rows,List.map_map,sumQ_range]
  simp only [Function.comp_def]
  trans ∑ j ∈ range 19,(atTerm c B delta j:ℝ)
  · apply Finset.sum_congr rfl
    intro j _
    cases h : pick B (row c.a c.b j) <;> simp [atTerm,h]
  · rw [show (19:ℕ)=9+10 by decide,split_sum]
    have hzero : (∑ j ∈ range 9,(atTerm c B delta j:ℝ))=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [atTerm,pick,show (row c.a c.b j).j<9 from mem_range.mp hj]
    rw [hzero,zero_add]

/-- Both exact checker base numerators: delta=2 for the angular
damp formula, delta=1 for the finite Gaussian amin formula. -/
theorem raw_bound (c : Cell) (hc : CellOK c) (B : Option ℚ) (hB : 0≤beta B)
    (delta : ℚ) (hdelta : 0<delta) :
    count c*(raw c B delta:ℝ)*(delta:ℝ)≤
      2*c.lam^2*groupBase (dep c) c.m (o c B) (g c B) := by
  let n := count c
  let F := fun i => (levelRow i c.m:ℝ)*((2:ℝ)^i)^2/2*min (o c B i) (g c B i)
  have hn := count_pos c hc
  have hdR : (0:ℝ)<delta := by exact_mod_cast hdelta
  have hF (i : ℕ) : 0≤F i := by
    dsimp [F]
    exact mul_nonneg (by positivity) (le_min (all_coeffs c hc B hB i).1
      (all_coeffs c hc B hB i).2.1)
  have hterm (j : ℕ) (hj : j<10) :
      n*(atTerm c B delta (9+j):ℝ)*(delta:ℝ)≤
        2*c.lam^2*F (c.pivot-3+j) := by
    let i := c.pivot-3+j
    let r := row c.a c.b (9+j)
    cases hp : pick B r with
    | none =>
      have hh : atTerm c B delta (9+j)=0 := by
        change (match pick B r with | none => 0 | some x => term c delta x)=0
        rw [hp]
      rw [hh]
      simp only [Rat.cast_zero,mul_zero,zero_mul]
      exact mul_nonneg (by positivity) (hF i)
    | some x =>
      have hs := picked_coeffs c hc B hB j hj x hp
      have hrow := (pick_data B r x hp).1
      have hphys := phys_at c hc B j hj
      change physical c B i=pick B r at hphys
      rw [hp] at hphys
      have hO : o c B i=(x.o:ℝ) := by simp [o,hphys]
      have hG : g c B i=(x.g:ℝ) := by simp [g,hphys]
      have hmin : 0≤min (x.o:ℝ) (x.g:ℝ) :=
        le_min (by exact_mod_cast hs.1) (by exact_mod_cast hs.2.1)
      have hpay := floor_payment c hc j hj
      change n*((r.tl:ℝ)*(1-(r.tu:ℝ)/(c.N:ℝ)))≤_ at hpay
      have hat : atTerm c B delta (9+j)=term c delta x := by
        change (match pick B r with | none => 0 | some y => term c delta y)=term c delta x
        rw [hp]
      rw [hat,term,hrow]
      have hrd := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rd (r.tl*min x.o x.g*(1-r.tu/c.N)/delta)) hn.le) hdR.le
      calc
        _ ≤ n*((r.tl*min x.o x.g*(1-r.tu/c.N)/delta:ℚ):ℝ)*(delta:ℝ) := hrd
        _ = n*((r.tl:ℝ)*(1-(r.tu:ℝ)/(c.N:ℝ)))*min (x.o:ℝ) (x.g:ℝ) := by
          push_cast [Rat.cast_min]
          field_simp [hdR.ne']
        _ ≤ (c.lam^2*(levelRow i c.m:ℝ)*((2:ℝ)^i)^2)*min (x.o:ℝ) (x.g:ℝ) :=
          mul_le_mul_of_nonneg_right hpay hmin
        _ = _ := by dsimp [F]; rw [hO,hG]; ring
  have hsum := Finset.sum_le_sum (s:=range 10) (fun j hj => hterm j (mem_range.mp hj))
  have hleft : (∑ j ∈ range 10,n*(atTerm c B delta (9+j):ℝ)*(delta:ℝ)) =
      n*(raw c B delta:ℝ)*(delta:ℝ) := by
    rw [← Finset.sum_mul,← Finset.mul_sum,← raw_eq]
  have hright : (∑ j ∈ range 10,2*c.lam^2*F (c.pivot-3+j)) =
      2*c.lam^2*(∑ j ∈ range 10,F (c.pivot-3+j)) := by
    rw [Finset.mul_sum]
  rw [hleft,hright] at hsum
  have hs := split_sum F (c.pivot-3) 10
  rw [show c.pivot-3+10=c.pivot+7 by have := hc.pivmin; omega] at hs
  have hpart : (∑ j ∈ range 10,F (c.pivot-3+j))≤∑ i ∈ range (c.pivot+7),F i := by
    have hpre := Finset.sum_nonneg (s:=range (c.pivot-3)) (fun i _ => hF i)
    linarith only [hs,hpre]
  have hfull := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (dep_ge c hc))
    (fun i _ _ => hF i)
  exact hsum.trans (mul_le_mul_of_nonneg_left (hpart.trans hfull) (by positivity))

lemma variance_upper (c : Cell) (hc : CellOK c) :
    c.lam^2*V c.m c.lam≤count c*(vu c:ℝ) := by
  have hN : (128:ℝ)≤c.N := by exact_mod_cast hc.Nmin
  exact actual_table_reference_upper c.a c.b c.pivot c.m c.lam c.u
    hc.apos.le hc.alo hc.bhi hc.lpos hc.piv hc.ulo hc.uhi (hN.trans hc.Nlo)

/-- Exact #422 damp, not an assumed scalar coefficient. -/
theorem damp_bound (c : Cell) (hc : CellOK c) (B : Option ℚ) (hB : 0≤beta B)
    (q : ℕ) (hvu : 0<vu c) (hd : 0≤damp (groups (rows c) B) c.N q (vu c)) :
    (damp (groups (rows c) B) c.N q (vu c):ℝ)*V c.m c.lam+
        (q:ℝ)*(9/32)/c.lam^2≤
      groupBase (dep c) c.m (o c B) (g c B) := by
  let D := (damp (groups (rows c) B) c.N q (vu c):ℝ)
  let n := count c
  let R := (raw c B 2:ℝ)
  have hn := count_pos c hc
  have hN := Npos c hc
  have hl := hc.lpos
  have hvr : (0:ℝ)<vu c := by exact_mod_cast hvu
  have hD0 : 0≤D := by dsimp [D]; exact_mod_cast hd
  have hd' : D≤(R-(9*(q:ℝ))/(32*(c.N:ℝ)))/(vu c:ℝ) := by
    change (down ((raw c B 2-9*(q:ℚ)/(32*c.N))/vu c):ℝ)≤_
    exact (rd _).trans_eq (by push_cast; rfl)
  have h1 := (le_div_iff₀ hvr).1 hd'
  have h2 := mul_le_mul_of_nonneg_left h1 hn.le
  have h3 := raw_bound c hc B hB 2 (by norm_num)
  have hbase : n*R≤c.lam^2*groupBase (dep c) c.m (o c B) (g c B) := by
    norm_num at h3
    linarith only [h3]
  have hq : (q:ℝ)*(9/32)≤n*(9*(q:ℝ)/(32*(c.N:ℝ))) := by
    have hh := mul_le_mul_of_nonneg_right hc.Nlo
      (show 0≤9*(q:ℝ)/(32*(c.N:ℝ)) by positivity)
    have he : (c.N:ℝ)*(9*(q:ℝ)/(32*(c.N:ℝ)))=(q:ℝ)*(9/32) := by
      field_simp [hN.ne']
    rw [he] at hh
    exact hh
  have hV := mul_le_mul_of_nonneg_left (variance_upper c hc) hD0
  have hgoal : c.lam^2*D*V c.m c.lam+(q:ℝ)*(9/32)≤
      c.lam^2*groupBase (dep c) c.m (o c B) (g c B) := by
    nlinarith only [h2,hbase,hq,hV]
  have he : c.lam^2*(D*V c.m c.lam+(q:ℝ)*(9/32)/c.lam^2) =
      c.lam^2*D*V c.m c.lam+(q:ℝ)*(9/32) := by
    field_simp [hl.ne']
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hl)).mp
  rw [he]
  exact hgoal

#print axioms raw_bound
#print axioms damp_bound

end
end Swarm.BBFM7.ConcreteAngularTable
