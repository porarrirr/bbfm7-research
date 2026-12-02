import Swarm.Contributions.BBFM7ConcreteAngularTable
import Swarm.Contributions.BBFM7SignedGaussianClosure

/-! Construct the actual selected AngularOK / GaussianOK witness for
every candidate considered by the exact rational reward fold. The
power-two case uses half of the separately rounded doubled extra,
not the double of a previously rounded power-one coefficient. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ConcreteAngularWitness

open ReferenceVariance RetainedFourier RetainedFourier.GoodPath
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open OuterUnconditionalCurvature
open DirectedScalarReplay LiteralRowTransport LiteralTableMoments
open SlabSourceBounds SlabQuadrature SignedSlabPayments SignedGaussianClosure
open ConcreteAngularTable

noncomputable section

def physIndex (c : Cell) (x : Group) : ℕ :=
  c.pivot-3+(x.row.j-9)

lemma selected_index (c : Cell) (B : Option ℚ) (x : Group)
    (hx : x∈groups (rows c) B) :
    ∃ j<10, x.row=row c.a c.b (9+j) ∧
      pick B (row c.a c.b (9+j))=some x ∧
      physIndex c x=c.pivot-3+j := by
  rw [groups_eq] at hx
  rcases List.mem_filterMap.mp hx with ⟨r,hr,hpick⟩
  rcases List.mem_map.mp hr with ⟨j,hj,hrj⟩
  subst r
  have hdata := pick_data B (row c.a c.b j) x hpick
  have h9 : 9≤j := hdata.2.1
  have h19 : j<19 := List.mem_range.mp hj
  let k := j-9
  have he : 9+k=j := by dsimp [k]; omega
  refine ⟨k,by dsimp [k]; omega,?_,?_,?_⟩
  · rw [he]; exact hdata.1
  · rw [he]; exact hpick
  · unfold physIndex
    rw [hdata.1]
    change c.pivot-3+(j-9)=c.pivot-3+k
    rfl

def fracQ (c : Cell) (x : Group) : ℚ :=
  let m0 := c.N/x.row.tu-1
  if x.row.pl=0 then 1 else min 1 (up ((3/2)/(x.row.pl*m0)))

def extraQ (c : Cell) (x : Group) (power : ℕ) : ℚ :=
  down ((power:ℚ)*x.row.tl*max 0 (x.o-x.g)*(1-x.row.tu/c.N)/(2*vu c))

/-- A chosen row is a real row of the polynomial. Both the probability
fraction and the exponent use the exact directed code. -/
def selectedCell (c : Cell) (B : Option ℚ) (d : ℚ)
    (x : Group) (power : ℕ) : AngularCell :=
  ⟨physIndex c x,(beta B:ℝ),(d:ℝ),
    (extraQ c x power:ℝ)/(power:ℝ),(fracQ c x:ℝ),
    o c B,g c B⟩

private lemma actual_count_floor (c : Cell) (hc : CellOK c)
    (j : ℕ) (hj : j<10) :
    let i := c.pivot-3+j
    let r := row c.a c.b (9+j)
    0<(c.N:ℝ)/(r.tu:ℝ)-1 ∧
      (c.N:ℝ)/(r.tu:ℝ)-1≤(levelRow i c.m:ℝ) := by
  let i := c.pivot-3+j
  let r := row c.a c.b (9+j)
  let t := c.lam*(2:ℝ)^i
  let n := count c
  let M := (levelRow i c.m:ℝ)
  obtain ⟨hr,htl,htu⟩ := row_info c hc j hj
  have ht : 0<t := by dsimp [t]; have := hc.lpos; positivity
  have htup : 0<(r.tu:ℝ) := ht.trans_le hr.le_tu
  have hN := Npos c hc
  have h128 : (128:ℝ)≤c.N := by exact_mod_cast hc.Nmin
  have h0 : 0<(c.N:ℝ)/(r.tu:ℝ)-1 := by
    have h : 1<(c.N:ℝ)/(r.tu:ℝ) := (lt_div_iff₀ htup).2 (by linarith only [htu,h128])
    linarith only [h]
  have hcap : n-t≤M*t := (capacity_bounds c.m i c.lam hc.lpos).1
  have h1 : (c.N:ℝ)/(r.tu:ℝ)≤n/t := by
    calc
      _ ≤ n/(r.tu:ℝ) := div_le_div_of_nonneg_right hc.Nlo htup.le
      _ ≤ _ := div_le_div_of_nonneg_left (count_pos c hc).le ht hr.le_tu
  have h2 : n/t≤M+1 := (div_le_iff₀ ht).2 (by nlinarith only [hcap])
  exact ⟨h0,by linarith only [h1,h2]⟩

/-- The literal fraction cap is sound even when the rounded pl vanishes. -/
theorem selected_fraction (c : Cell) (hc : CellOK c) (B : Option ℚ)
    (x : Group) (hx : x∈groups (rows c) B) :
    let i := physIndex c x
    i<dep c ∧ 0<levelRow i c.m ∧
      0≤(fracQ c x:ℝ) ∧ (fracQ c x:ℝ)≤1 ∧
      min 1 ((3/2)/(SmallTilt.prob (levelTilt i (ztilt c.lam))*
        (levelRow i c.m:ℝ)))≤(fracQ c x:ℝ) := by
  obtain ⟨j,hj,hrow,hpick,hi⟩ := selected_index c B x hx
  let i := c.pivot-3+j
  let r := row c.a c.b (9+j)
  let t := c.lam*(2:ℝ)^i
  let M := (levelRow i c.m:ℝ)
  let m0 := (c.N:ℝ)/(r.tu:ℝ)-1
  obtain ⟨hr,htl,htu⟩ := row_info c hc j hj
  obtain ⟨hm0,hM⟩ := actual_count_floor c hc j hj
  change 0<m0 at hm0
  dsimp [m0] at hm0
  change m0≤M at hM
  have hMpos := hm0.trans_le hM
  have hMR : (0:ℝ)<(levelRow i c.m:ℝ) := by simpa [M] using hMpos
  have hMp : 0<levelRow i c.m := by exact_mod_cast hMR
  have hidep : i<dep c := by
    have h := dep_ge c hc
    dsimp [i]
    have := hc.pivmin
    omega
  have hp : 0<p t := by unfold p; positivity
  have hpt : SmallTilt.prob (levelTilt i (ztilt c.lam))=p t :=
    (tilt_probability i c.lam).1
  change physIndex c x<dep c ∧ 0<levelRow (physIndex c x) c.m ∧ _
  rw [hi]
  refine ⟨hidep,hMp,?_,?_,?_⟩
  · unfold fracQ
    rw [hrow]
    split_ifs with hp0
    · norm_num
    · have hpl : 0<r.pl := lt_of_le_of_ne hr.pl_nonneg (Ne.symm hp0)
      have hm0Q : 0<c.N/r.tu-1 := by exact_mod_cast hm0
      have hq : 0≤(3/2:ℚ)/(r.pl*(c.N/r.tu-1)) := by positivity
      have hu := hq.trans (le_up ((3/2)/(r.pl*(c.N/r.tu-1))))
      exact_mod_cast le_min (by norm_num : (0:ℚ)≤1) hu
  · unfold fracQ
    split_ifs
    · norm_num
    · exact_mod_cast min_le_left (1:ℚ) _
  · rw [hpt]
    unfold fracQ
    rw [hrow]
    split_ifs with hp0
    · norm_num
    · have hpl : 0<r.pl := lt_of_le_of_ne hr.pl_nonneg (Ne.symm hp0)
      have hplR : (0:ℝ)<r.pl := by exact_mod_cast hpl
      have hprod : (r.pl:ℝ)*m0≤p t*M :=
        mul_le_mul hr.pl_le hM hm0.le hp.le
      have hq : (3/2:ℝ)/(p t*M)≤(3/2)/((r.pl:ℝ)*m0) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hplR hm0) hprod
      have hu : (3/2:ℝ)/((r.pl:ℝ)*m0)≤
          (up ((3/2)/(r.pl*(c.N/r.tu-1))):ℝ) := by
        apply le_trans _ (ru _)
        push_cast
        rfl
      push_cast [Rat.cast_min]
      exact min_le_min le_rfl (hq.trans hu)

/-- The power-specific coefficient must be divided back by power.
In particular c2/2, not c1, is the actual witness for a squared
reward. Down(2*x) can be strictly greater than 2*down(x). -/
theorem selected_extra (c : Cell) (hc : CellOK c) (B : Option ℚ)
    (_hB : 0≤beta B) (x : Group) (hx : x∈groups (rows c) B)
    (power : ℕ) (hpower : 0<power) (hvu : 0<vu c) :
    let i := physIndex c x
    let C := (extraQ c x power:ℝ)/(power:ℝ)
    0≤C ∧ C*V c.m c.lam≤
      (levelRow i c.m:ℝ)*((2:ℝ)^i)^2/2*max 0 (o c B i-g c B i) := by
  obtain ⟨j,hj,hrow,hpick,hi⟩ := selected_index c B x hx
  let i := c.pivot-3+j
  let r := row c.a c.b (9+j)
  let t := c.lam*(2:ℝ)^i
  let n := count c
  let C := (extraQ c x power:ℝ)/(power:ℝ)
  let z := max 0 ((x.o:ℝ)-(x.g:ℝ))
  obtain ⟨hr,htl,htu⟩ := row_info c hc j hj
  have hN := Npos c hc
  have hn := count_pos c hc
  have hN128 : (128:ℝ)≤c.N := by exact_mod_cast hc.Nmin
  have htuN : (r.tu:ℝ)≤c.N := by linarith only [htu,hN128]
  have hfac : 0≤1-(r.tu:ℝ)/(c.N:ℝ) := sub_nonneg.mpr ((div_le_one hN).2 htuN)
  have hfacQ : 0≤1-r.tu/c.N := by exact_mod_cast hfac
  have hP : (0:ℝ)<power := by exact_mod_cast hpower
  have hV : (0:ℝ)<vu c := by exact_mod_cast hvu
  have hCQ : 0≤extraQ c x power := by
    unfold extraQ
    rw [hrow]
    apply down_nonneg'
    have hmax : 0≤max 0 (x.o-x.g) := le_max_left _ _
    positivity
  have hC0 : 0≤C := div_nonneg (by exact_mod_cast hCQ) hP.le
  have hC : C≤(r.tl:ℝ)*z*(1-(r.tu:ℝ)/(c.N:ℝ))/(2*(vu c:ℝ)) := by
    apply (div_le_iff₀ hP).2
    unfold extraQ
    rw [hrow]
    apply le_trans (rd _) _
    push_cast [Rat.cast_max]
    dsimp [z]
    apply le_of_eq
    ring
  have h1 := (le_div_iff₀ (show 0<2*(vu c:ℝ) by positivity)).1 hC
  have h2 := mul_le_mul_of_nonneg_left h1 hn.le
  have hf := floor_payment c hc j hj
  have hz : 0≤z := le_max_left _ _
  have h3 := mul_le_mul_of_nonneg_right hf hz
  have h4 := mul_le_mul_of_nonneg_left (variance_upper c hc) hC0
  have h5 : 2*(c.lam^2*(C*V c.m c.lam))≤
      c.lam^2*((levelRow i c.m:ℝ)*((2:ℝ)^i)^2*z) := by
    change n*((r.tl:ℝ)*(1-(r.tu:ℝ)/(c.N:ℝ)))*z≤_ at h3
    nlinarith only [h2,h3,h4]
  have h6 : c.lam^2*(2*(C*V c.m c.lam))≤
      c.lam^2*((levelRow i c.m:ℝ)*((2:ℝ)^i)^2*z) := by
    nlinarith only [h5]
  have h7 := (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hc.lpos)).mp h6
  have hphys := phys_at c hc B j hj
  rw [hpick] at hphys
  have ho : o c B i=(x.o:ℝ) := by simp [o,i,hphys]
  have hg : g c B i=(x.g:ℝ) := by simp [g,i,hphys]
  change 0≤C ∧ C*V c.m c.lam≤_
  rw [hi]
  change 0≤C ∧ C*V c.m c.lam≤(levelRow i c.m:ℝ)*((2:ℝ)^i)^2/2*
    max 0 (o c B i-g c B i)
  rw [ho,hg]
  exact ⟨hC0,by dsimp [z] at h7; linarith only [h7]⟩

/-- Actual witness from any positive certified base coefficient.
The base premise is discharged by damp_bound or gaussian_base below. -/
theorem selected_OK (c : Cell) (hc : CellOK c) (B : Option ℚ) (hB : 0≤beta B)
    (d : ℚ) (q : ℕ) (hd : 0<d) (hvu : 0<vu c)
    (hbase : (d:ℝ)*V c.m c.lam+(q:ℝ)*(9/32)/c.lam^2≤
      groupBase (dep c) c.m (o c B) (g c B))
    (x : Group) (hx : x∈groups (rows c) B) (power : ℕ) (hp : 0<power) :
    AngularOK c.m c.lam q (selectedCell c B d x power) := by
  have hf := selected_fraction c hc B x hx
  have he := selected_extra c hc B hB x hx power hp hvu
  exact {
    index := hf.1
    row := hf.2.1
    dampPos := by
      change (0:ℝ)<(d:ℝ)
      exact_mod_cast hd
    extraNonneg := he.1
    fracNonneg := hf.2.2.1
    fracLe := hf.2.2.2.1
    fracBound := hf.2.2.2.2
    originalBound := fun i _ => (all_coeffs c hc B hB i).2.2.1
    mergedBound := fun i _ => (all_coeffs c hc B hB i).2.2.2
    baseBound := hbase
    extraBound := he.2 }

theorem actual_angular_OK (c : Cell) (hc : CellOK c) (B : Option ℚ)
    (hB : 0≤beta B) (q : ℕ) (hvu : 0<vu c)
    (hd : 0<damp (groups (rows c) B) c.N q (vu c))
    (x : Group) (hx : x∈groups (rows c) B) (power : ℕ) (hp : 0<power) :
    AngularOK c.m c.lam q
      (selectedCell c B (damp (groups (rows c) B) c.N q (vu c)) x power) :=
  selected_OK c hc B hB _ q hd hvu (damp_bound c hc B hB q hvu hd.le) x hx power hp

def fallback (c : Cell) (B : Option ℚ) (d : ℚ) : AngularCell :=
  ⟨0,(beta B:ℝ),(d:ℝ),0,1,o c B,g c B⟩

/-- The initial J in the fold has an actual witness too; no chosen
angular group or strictly positive extra is required. -/
theorem fallback_OK (c : Cell) (hc : CellOK c) (B : Option ℚ) (hB : 0≤beta B)
    (d : ℚ) (q : ℕ) (hd : 0<d)
    (hbase : (d:ℝ)*V c.m c.lam+(q:ℝ)*(9/32)/c.lam^2≤
      groupBase (dep c) c.m (o c B) (g c B)) :
    AngularOK c.m c.lam q (fallback c B d) := by
  have hm : 0<c.m := by
    by_contra! hh
    have he : c.m=0 := by omega
    have h := count_pos c hc
    simp [count,he] at h
  exact {
    index := by simp [fallback,depth]
    row := by simpa [fallback,levelRow] using hm
    dampPos := by
      change (0:ℝ)<(d:ℝ)
      exact_mod_cast hd
    extraNonneg := by norm_num [fallback]
    fracNonneg := by norm_num [fallback]
    fracLe := by norm_num [fallback]
    fracBound := by exact min_le_left _ _
    originalBound := fun i _ => (all_coeffs c hc B hB i).2.2.1
    mergedBound := fun i _ => (all_coeffs c hc B hB i).2.2.2
    baseBound := hbase
    extraBound := by
      change 0*V c.m c.lam≤_
      rw [zero_mul]
      exact mul_nonneg (by positivity) (le_max_left _ _) }

def amin (c : Cell) (U : Option ℚ) : ℚ :=
  match U with
  | none => down (2*damp (groups (rows c) none) c.N 0 (vu c))
  | some _ => down (raw c none 1/vu c)

/-- The finite Gaussian numerator uses delta=1, so it cannot be
identified with twice the already rounded delta=2 numerator. -/
theorem gaussian_base (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hvu : 0<vu c) (hv : 0<V c.m c.lam) (hamin : 16/25≤amin c U) :
    ((amin c U:ℝ)/2)*V c.m c.lam≤
      groupBase (dep c) c.m (o c none) (g c none) := by
  have hA : 0≤amin c U := (by norm_num : (0:ℚ)≤16/25).trans hamin
  cases U with
  | none =>
    let D := damp (groups (rows c) none) c.N 0 (vu c)
    have ha : amin c none≤2*D := down_le _
    have hD : 0≤D := by linarith only [hA,ha]
    have hb := damp_bound c hc none (by norm_num [beta]) 0 hvu hD
    have haR : (amin c none:ℝ)≤2*(D:ℝ) := by exact_mod_cast ha
    have h := mul_le_mul_of_nonneg_right
      (show (amin c none:ℝ)/2≤(D:ℝ) by linarith only [haR]) hv.le
    simpa [D] using h.trans (by simpa using hb)
  | some U =>
    let n := count c
    have hn := count_pos c hc
    have hA0 : 0≤(amin c (some U):ℝ) := by exact_mod_cast hA
    have hvr : (0:ℝ)<vu c := by exact_mod_cast hvu
    have ha : (amin c (some U):ℝ)≤(raw c none 1:ℝ)/(vu c:ℝ) := by
      change (down (raw c none 1/vu c):ℝ)≤_
      simpa using rd (raw c none 1/vu c)
    have ha' := (le_div_iff₀ hvr).1 ha
    have h1 := mul_le_mul_of_nonneg_left ha' hn.le
    have h2 := raw_bound c hc none (by norm_num [beta]) 1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left (variance_upper c hc) hA0
    have he : c.lam^2*((amin c (some U):ℝ)*V c.m c.lam)≤
        c.lam^2*(2*groupBase (dep c) c.m (o c none) (g c none)) := by
      norm_num at h2
      nlinarith only [h1,h2,h3]
    have he' := (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hc.lpos)).mp he
    linarith only [he']

theorem gaussian_of_angular_zero (c : Cell) (w : AngularCell)
    (hbeta : w.beta=0) (hd : 8/25≤w.damp)
    (h : AngularOK c.m c.lam 0 w) : GaussianOK c.m c.lam w := by
  refine {
    index := h.index, row := h.row, dampMin := hd
    extraNonneg := h.extraNonneg, fracNonneg := h.fracNonneg, fracLe := h.fracLe
    fracBound := h.fracBound
    originalBound := ?_, mergedBound := ?_, baseBound := ?_
    extraBound := h.extraBound }
  · intro i hi
    have hh := h.originalBound i hi
    rw [hbeta] at hh
    simpa [original,sinc7,ztilt] using hh
  · intro i hi
    have hh := h.mergedBound i hi
    rw [hbeta] at hh
    simpa [merged,sinc7,ztilt] using hh
  · simpa using h.baseBound

theorem actual_gaussian_OK (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hvu : 0<vu c) (hv : 0<V c.m c.lam) (hamin : 16/25≤amin c U)
    (x : Group) (hx : x∈groups (rows c) none) (power : ℕ) (hp : 0<power) :
    GaussianOK c.m c.lam (selectedCell c none (amin c U/2) x power) := by
  have hamR0 : ((16/25:ℚ):ℝ)≤((amin c U:ℚ):ℝ) := Rat.cast_le.mpr hamin
  have hamR : (16/25:ℝ)≤(amin c U:ℝ) := by simpa using hamR0
  have hd : 0<amin c U/2 := by linarith only [hamin]
  have hb := gaussian_base c hc U hvu hv hamin
  have hbase : ((amin c U/2:ℚ):ℝ)*V c.m c.lam+
      ((0:ℕ):ℝ)*(9/32)/c.lam^2≤groupBase (dep c) c.m (o c none) (g c none) := by
    push_cast
    simpa using hb
  apply gaussian_of_angular_zero c _ (by norm_num [selectedCell,beta])
  · change (8/25:ℝ)≤((amin c U/2:ℚ):ℝ)
    push_cast
    linarith only [hamR]
  · exact selected_OK c hc none (by norm_num [beta]) _ 0 hd hvu hbase x hx power hp

/-- General even-power payment: for power=1 this is rewardPayment;
for power=2,n=3 it is squarePayment. -/
def powerPayment (w : AngularCell) (a : ℝ) (b : Option ℝ) (n power : ℕ) : ℝ :=
  w.frac*evenMoment w.damp a b n+
    (1-w.frac)*evenMoment (w.damp+(power:ℝ)*w.extra) a b n

lemma onePayment (w : AngularCell) (a : ℝ) (b : Option ℝ) (n : ℕ) :
    powerPayment w a b n 1=rewardPayment w a b n := by
  simp [powerPayment,rewardPayment]

lemma twoPayment (w : AngularCell) (a : ℝ) (b : Option ℝ) :
    powerPayment w a b 3 2=squarePayment w a b 3 := by
  simp [powerPayment,squarePayment]

private lemma fold_invariant {α γ : Type*} (xs : List α) (f : γ→α→γ)
    (P : γ→Prop) (z : γ) (hz : P z)
    (h : ∀ x∈xs,∀ a,P a→P (f a x)) : P (xs.foldl f z) := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    exact ih (f z x) (h x (by simp) z hz)
      (fun y hy => h y (by simp [hy]))

/-- Exact reward-fold step. Its arithmetic is definitionally the
checker step; no optimizing choice is assumed as a premise. -/
def step (c : Cell) (a : ℚ) (b : Option ℚ) (d : ℚ)
    (n power : ℕ) (ans : ℚ) (x : Group) : ℚ :=
  let diff := max 0 (x.o-x.g)
  let f := fracQ c x
  let e := extraQ c x power
  if diff>0 ∧ e>0 ∧ f<1 then
    min ans (up (f*moment d a b (2*n)+(1-f)*moment (d+e) a b (2*n)))
  else ans

lemma reward_eq (c : Cell) (B : Option ℚ) (a : ℚ) (b : Option ℚ)
    (d : ℚ) (n power : ℕ) :
    DirectedScalarReplay.reward (groups (rows c) B) c.N a b d (2*n) (vu c) power =
      (groups (rows c) B).foldl (step c a b d n power) (moment d a b (2*n)) := rfl

/-- Witness extraction for the literal minimum, including its initial
no-extra candidate. The sole outstanding interface hM is the
directed quadrature soundness result, not an angular or path premise. -/
theorem reward_witness (c : Cell) (hc : CellOK c) (B : Option ℚ) (hB : 0≤beta B)
    (d : ℚ) (q : ℕ) (hd : 0<d) (hvu : 0<vu c)
    (hbase : (d:ℝ)*V c.m c.lam+(q:ℝ)*(9/32)/c.lam^2≤
      groupBase (dep c) c.m (o c B) (g c B))
    (a : ℚ) (b : Option ℚ) (n power : ℕ) (hp : 0<power)
    (hM : ∀ x : ℚ, d≤x →
      evenMoment (x:ℝ) (a:ℝ) (b.map (fun y => (y:ℝ))) n≤
        (moment x a b (2*n):ℝ)) :
    ∃ w : AngularCell, AngularOK c.m c.lam q w ∧ w.beta=(beta B:ℝ) ∧
      w.damp=(d:ℝ) ∧
      powerPayment w (a:ℝ) (b.map (fun y => (y:ℝ))) n power≤
        (DirectedScalarReplay.reward (groups (rows c) B) c.N a b d (2*n) (vu c) power:ℝ) := by
  let P := fun ans : ℚ => ∃ w : AngularCell,
    AngularOK c.m c.lam q w ∧ w.beta=(beta B:ℝ) ∧ w.damp=(d:ℝ) ∧
      powerPayment w (a:ℝ) (b.map (fun y => (y:ℝ))) n power≤(ans:ℝ)
  let gs := groups (rows c) B
  let J := moment d a b (2*n)
  have hinit : P J := by
    refine ⟨fallback c B d,fallback_OK c hc B hB d q hd hbase,rfl,rfl,?_⟩
    simpa [powerPayment,fallback,J] using hM d le_rfl
  have hstep : ∀ x∈gs,∀ ans,P ans→P (step c a b d n power ans x) := by
    intro x hx ans hAns
    let f := fracQ c x
    let e := extraQ c x power
    let w := selectedCell c B d x power
    have hw := selected_OK c hc B hB d q hd hvu hbase x hx power hp
    unfold step
    dsimp only
    split_ifs with hguard
    · let Y := up (f*J+(1-f)*moment (d+e) a b (2*n))
      have he : 0<e := hguard.2.1
      have hfeq : w.frac=(f:ℝ) := rfl
      have hP : (0:ℝ)<power := by exact_mod_cast hp
      have hde : w.damp+(power:ℝ)*w.extra=((d+e:ℚ):ℝ) := by
        change (d:ℝ)+(power:ℝ)*((e:ℝ)/(power:ℝ))=((d+e:ℚ):ℝ)
        push_cast
        field_simp [hP.ne']
      have hpay : powerPayment w (a:ℝ) (b.map (fun y => (y:ℝ))) n power≤(Y:ℝ) := by
        unfold powerPayment
        rw [hde,hfeq]
        change (f:ℝ)*evenMoment (d:ℝ) (a:ℝ) (b.map (fun y => (y:ℝ))) n+
          (1-(f:ℝ))*evenMoment ((d+e:ℚ):ℝ) (a:ℝ) (b.map (fun y => (y:ℝ))) n≤_
        apply le_trans _ (ru _)
        push_cast
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hM d le_rfl) hw.fracNonneg)
          (mul_le_mul_of_nonneg_left
            (by
              have hh := hM (d+e) (by linarith only [he])
              simpa [Rat.cast_add] using hh)
            (sub_nonneg.mpr hw.fracLe))
      change P (min ans Y)
      by_cases h : ans≤Y
      · simpa [min_eq_left h] using hAns
      · rw [min_eq_right (le_of_not_ge h)]
        exact ⟨w,hw,rfl,rfl,hpay⟩
    · exact hAns
  have hout := fold_invariant gs (step c a b d n power) P J hinit hstep
  rw [reward_eq]
  exact hout

theorem actual_reward_witness (c : Cell) (hc : CellOK c) (B : Option ℚ)
    (hB : 0≤beta B) (q : ℕ) (hvu : 0<vu c)
    (hd : 0<damp (groups (rows c) B) c.N q (vu c))
    (a : ℚ) (b : Option ℚ) (n power : ℕ) (hp : 0<power)
    (hM : ∀ x : ℚ, damp (groups (rows c) B) c.N q (vu c)≤x →
      evenMoment (x:ℝ) (a:ℝ) (b.map (fun y => (y:ℝ))) n≤
        (moment x a b (2*n):ℝ)) :
    let d := damp (groups (rows c) B) c.N q (vu c)
    ∃ w : AngularCell, AngularOK c.m c.lam q w ∧ w.beta=(beta B:ℝ) ∧ w.damp=(d:ℝ) ∧
      powerPayment w (a:ℝ) (b.map (fun y => (y:ℝ))) n power≤
        (DirectedScalarReplay.reward (groups (rows c) B) c.N a b d (2*n) (vu c) power:ℝ) :=
  reward_witness c hc B hB _ q hd hvu (damp_bound c hc B hB q hvu hd.le)
    a b n power hp hM

theorem actual_gaussian_reward_witness (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hvu : 0<vu c) (hv : 0<V c.m c.lam) (hamin : 16/25≤amin c U)
    (a : ℚ) (b : Option ℚ) (n power : ℕ) (hp : 0<power)
    (hM : ∀ x : ℚ, amin c U/2≤x →
      evenMoment (x:ℝ) (a:ℝ) (b.map (fun y => (y:ℝ))) n≤
        (moment x a b (2*n):ℝ)) :
    ∃ w : AngularCell, GaussianOK c.m c.lam w ∧
      powerPayment w (a:ℝ) (b.map (fun y => (y:ℝ))) n power≤
        (DirectedScalarReplay.reward (groups (rows c) none) c.N a b
          (amin c U/2) (2*n) (vu c) power:ℝ) := by
  have hd : 0<amin c U/2 := by linarith only [hamin]
  have hbase : ((amin c U/2:ℚ):ℝ)*V c.m c.lam+
      ((0:ℕ):ℝ)*(9/32)/c.lam^2≤groupBase (dep c) c.m (o c none) (g c none) := by
    push_cast
    simpa using gaussian_base c hc U hvu hv hamin
  obtain ⟨w,hw,hbeta,hdamp,hpay⟩ := reward_witness c hc none (by norm_num [beta])
    (amin c U/2) 0 hd hvu hbase a b n power hp hM
  have ham0 : ((16/25:ℚ):ℝ)≤((amin c U:ℚ):ℝ) := Rat.cast_le.mpr hamin
  have ham : (16/25:ℝ)≤(amin c U:ℝ) := by simpa using ham0
  refine ⟨w,gaussian_of_angular_zero c w (by simpa [beta] using hbeta) ?_ hw,hpay⟩
  rw [hdamp]
  push_cast
  linarith only [ham]

#print axioms actual_angular_OK
#print axioms actual_gaussian_OK
#print axioms actual_reward_witness
#print axioms actual_gaussian_reward_witness

end
end Swarm.BBFM7.ConcreteAngularWitness
