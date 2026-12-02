import Swarm.Contributions.BBFM7LiteralLowArcTable

/-! The unchanged #422 positive variance-displacement budget is sound on
the literal conditioned joint law. In particular the U=none branch is
normalized by the actual N, not by the left endpoint of the cell.
Only the omitted fine tail costs anything; the omitted coarse tail
has the correct (nonpositive) sign. No independent lag assumption. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralVarianceTable

open ReferenceVariance RetainedFourier RetainedFourier.GoodPath
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open OuterReferenceMoments OuterDependentMoments ActualSignedArc128
open SourcePathKernel.AllTiltDisplacement
open DirectedScalarReplay LiteralRowTransport LiteralTableMoments
open LiteralLowArcTable

noncomputable section

def coeff (t : ℝ) : ℝ := t^2*max 0 (4*v (2*t)-2*v t)

lemma coeff_nonneg (t : ℝ) : 0 ≤ coeff t :=
  mul_nonneg (sq_nonneg t) (le_max_left _ _)

private lemma ppos (t : ℝ) : 0 < p t := by
  unfold p
  positivity

/-- Fine scales: use the actual p-weighted moment instead of first
dividing by p, so that no exponential interval is needed outside the table. -/
lemma coeff_le (t : ℝ) (ht : 0 ≤ t) : coeff t ≤ 2*t^2*p t := by
  have hv := v_antitone ht (show t≤2*t by linarith)
  have hp := p_nonneg t
  have hvp : v t≤p t := by unfold v; nlinarith only [sq_nonneg (p t)]
  have h : max 0 (4*v (2*t)-2*v t)≤2*p t :=
    max_le (by linarith only [hp]) (by linarith only [hv,hvp])
  unfold coeff
  calc
    _ ≤ t^2*(2*p t) := mul_le_mul_of_nonneg_left h (sq_nonneg t)
    _ = _ := by ring

/-- At coarse strides the positive part is identically zero, rather
than merely exponentially small. This permits the unchanged 1e-5 pad
in #422 for arbitrary actual depth. -/
lemma coeff_coarse_zero (t : ℝ) (ht : 64≤t) : coeff t=0 := by
  let y := Real.exp (-t)
  have hy : 0<y := Real.exp_pos _
  have hy1 : y≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hy8 : y≤1/8 := by
    dsimp [y]
    rw [Real.exp_neg,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (by linarith only [Real.add_one_le_exp t,ht])
  have hden : (1+y)^2≤4 := by
    have h := pow_le_pow_left₀ (show 0≤1+y by positivity)
      (show 1+y≤2 by linarith only [hy1]) 2
    norm_num at h
    exact h
  have hlo : y/4≤v t := by
    rw [v_neg_formula]
    change y/4≤y/(1+y)^2
    apply (le_div_iff₀ (by positivity : 0<(1+y)^2)).2
    nlinarith only [mul_le_mul_of_nonneg_left hden (show 0≤y/4 by positivity)]
  have hhi : v (2*t)≤y^2 := by
    have h := v_le_decay (2*t)
    rw [exp_double_neg] at h
    exact h
  have h : 4*v (2*t)-2*v t≤0 := by
    nlinarith only [hlo,hhi,mul_le_mul_of_nonneg_right hy8 hy.le]
  simp [coeff,max_eq_left h]

/-- n is the actual count m*lambda; s=1 on finite cells, s=n on
the unbounded band. Both capacity and actual marginal moment are used. -/
def kernel (n s t : ℝ) : ℝ :=
  coeff t*min (n/s/t) ((3/2)/(p t*s))

lemma kernel_nonneg (n s t : ℝ) (hn : 0≤n) (hs : 0<s) (ht : 0≤t) :
    0≤kernel n s t := by
  unfold kernel
  exact mul_nonneg (coeff_nonneg _) (le_min
    (div_nonneg (div_nonneg hn hs.le) ht)
    (div_nonneg (by norm_num) (mul_nonneg (ppos t).le hs.le)))

lemma kernel_fine (n s t : ℝ) (_hn : 0≤n) (hs : 0<s) (ht : 0≤t) :
    kernel n s t≤(3/s)*t^2 := by
  have hp := ppos t
  have h0 : 0≤(3/2:ℝ)/(p t*s) := by positivity
  unfold kernel
  calc
    _ ≤ coeff t*((3/2)/(p t*s)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (coeff_nonneg _)
    _ ≤ (2*t^2*p t)*((3/2)/(p t*s)) :=
      mul_le_mul_of_nonneg_right (coeff_le t ht) h0
    _ = _ := by field_simp [hp.ne',hs.ne']

lemma kernel_coarse (n s t : ℝ) (ht : 64≤t) : kernel n s t=0 := by
  simp [kernel,coeff_coarse_zero t ht]

/-- Literal expected lag bound at a physical level. The second bound
is the verified #292 marginal moment and the first is source support. -/
theorem actual_lag_payment (d m i : ℕ) (lam : ℝ) (hl : 0<lam) (hi : i<d) :
    let z := Real.exp (-lam)
    let t := lam*(2:ℝ)^i
    let A := jointExpect d m m 0 z (fun l => (l i:ℝ))
    0≤A ∧ A*t≤(m:ℝ)*lam ∧ p t*A≤3/2 := by
  let z := Real.exp (-lam)
  let t := lam*(2:ℝ)^i
  let A := jointExpect d m m 0 z (fun l => (l i:ℝ))
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have ht : 0<t := by dsimp [t]; positivity
  have hA : 0≤A := joint_nonneg_all d m m 0 le_rfl z hz.le _
    (fun _ => Nat.cast_nonneg _)
  have hcap : A≤(levelRow i m:ℝ) := by
    have h := joint_mono_cap d m m 0 le_rfl z hz.le
      (fun l => (l i:ℝ)) (fun _ => (levelRow i m:ℝ))
      (fun l h => by
        rw [levelRow_div]
        exact_mod_cast h i hi)
    rw [joint_const d m m 0 le_rfl z hz.le] at h
    exact h
  have hcap' : A*t≤(m:ℝ)*lam :=
    (mul_le_mul_of_nonneg_right hcap ht.le).trans (capacity_bounds m i lam hl).2
  have hp : SmallTilt.prob (levelTilt i z)=p t := by
    change probability (levelTilt i z)=p t
    exact (tilt_probability i lam).1
  have hM := (actual_scaled_lag_moments i m 0 z hz hz1).1
  rw [← joint_marginal d i m m 0 hi le_rfl z hz.le
    (fun n => SmallTilt.prob (levelTilt i z)*(n:ℝ)),
    joint_scale d m m 0 le_rfl z hz.le,hp] at hM
  exact ⟨hA,hcap',hM⟩

/-- Direct source bound in terms of the pointwise normalized kernel,
not an assumed positive-variance moment. -/
theorem actual_variance_kernel (d m : ℕ) (lam s : ℝ)
    (hl : 0<lam) (hs : 0<s) :
    (lam^2/s)*jointExpect d m m 0 (Real.exp (-lam))
      (varShift d (Real.exp (-lam))) ≤
      ∑ i ∈ range d,kernel ((m:ℝ)*lam) s (lam*(2:ℝ)^i) := by
  let z := Real.exp (-lam)
  have hz : 0<z := Real.exp_pos _
  have hEq : (lam^2/s)*jointExpect d m m 0 z (varShift d z) =
      ∑ i ∈ range d, ((lam*(2:ℝ)^i)^2/s)*
        (4*v (2*(lam*(2:ℝ)^i))-2*v (lam*(2:ℝ)^i))*
        jointExpect d m m 0 z (fun l => (l i:ℝ)) := by
    unfold varShift
    rw [joint_finset_sum (range d) d m m 0 le_rfl z hz.le,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [joint_scale d m m 0 le_rfl z hz.le]
    have h := tilt_probability i lam
    change probability (levelTilt i z)=p (lam*(2:ℝ)^i) ∧
      probability ((levelTilt i z)^2)=p (2*(lam*(2:ℝ)^i)) at h
    rw [h.1,h.2]
    change (lam^2/s)*(((2:ℝ)^i)^2*
      (4*v (2*(lam*(2:ℝ)^i))-2*v (lam*(2:ℝ)^i))*
      jointExpect d m m 0 z (fun l => (l i:ℝ))) = _
    ring
  change (lam^2/s)*jointExpect d m m 0 z (varShift d z) ≤ _
  rw [hEq]
  apply Finset.sum_le_sum
  intro i hi
  let t := lam*(2:ℝ)^i
  let A := jointExpect d m m 0 z (fun l => (l i:ℝ))
  let n := (m:ℝ)*lam
  have ht : 0<t := by dsimp [t]; positivity
  have hp := ppos t
  have h := actual_lag_payment d m i lam hl (mem_range.mp hi)
  change 0≤A ∧ A*t≤n ∧ p t*A≤3/2 at h
  have hcap : A/s≤n/s/t := by
    apply (le_div_iff₀ ht).2
    calc
      _ = (A*t)/s := by ring
      _ ≤ n/s := div_le_div_of_nonneg_right h.2.1 hs.le
  have hmom : A/s≤(3/2)/(p t*s) := by
    apply (le_div_iff₀ (mul_pos hp hs)).2
    calc
      _ = p t*A := by field_simp [hs.ne']
      _ ≤ _ := h.2.2
  change (t^2/s)*(4*v (2*t)-2*v t)*A≤kernel n s t
  calc
    _ = t^2*(A/s)*(4*v (2*t)-2*v t) := by ring
    _ ≤ t^2*(A/s)*max 0 (4*v (2*t)-2*v t) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _)
        (mul_nonneg (sq_nonneg t) (div_nonneg h.1 hs.le))
    _ = coeff t*(A/s) := by unfold coeff; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hcap hmom) (coeff_nonneg _)

/-- Normalized count ceiling and scale floor for the unchanged checker. -/
def countCeil (U : Option ℚ) : ℚ := U.getD 1
def scaleFloor (N : ℚ) (U : Option ℚ) : ℚ :=
  match U with | none => N | some _ => 1

def rowPay (r : Row) (W L : ℚ) : ℚ :=
  up (r.vd*(if r.pl>0 then min (W/r.tl) ((3/2)/(r.pl*L)) else W/r.tl))

def tableD (a b N : ℚ) (U : Option ℚ) : ℚ :=
  sumQ ((List.range 19).map (fun j =>
    rowPay (row a b j) (countCeil U) (scaleFloor N U)))+
    (1/10^5)/scaleFloor N U

/-- Verbatim extraction of the let-bound D in DirectedScalarReplay.margin. -/
def literalD (a b N : ℚ) (U : Option ℚ) : ℚ :=
  let rs := (List.range 19).map (row a b)
  sumQ (rs.map (fun r =>
    let cap := match U with
      | none => 1/r.tl
      | some u => u/r.tl
    let cap := if r.pl>0 then min cap
      (match U with | none => (3/2)/(r.pl*N) | some _ => (3/2)/r.pl) else cap
    up (r.vd*cap)))+
      (match U with | none => (1/10^5)/N | some _ => 1/10^5)

theorem literalD_eq (a b N : ℚ) (U : Option ℚ) :
    literalD a b N U=tableD a b N U := by
  cases U <;> simp [literalD,tableD,rowPay,countCeil,scaleFloor,List.map_map,Function.comp_def]

/-- One exact #422 row, including the pl=0 branch. -/
theorem row_kernel_payment (r : Row) (n s t : ℝ) (W L : ℚ)
    (hn : 0≤n) (hs : 0<s) (ht : 0<t)
    (hW : n/s≤(W:ℝ)) (hL : (L:ℝ)≤s) (hL0 : 0<L)
    (htl : 0<r.tl) (hr : RowSound r t) :
    kernel n s t≤(rowPay r W L:ℝ) := by
  have htlR : (0:ℝ)<r.tl := by exact_mod_cast htl
  have hLR : (0:ℝ)<L := by exact_mod_cast hL0
  have hWR : 0≤(W:ℝ) := (div_nonneg hn hs.le).trans hW
  have hp := ppos t
  have hcap : n/s/t≤(W:ℝ)/(r.tl:ℝ) := by
    calc
      _ ≤ (W:ℝ)/t := div_le_div_of_nonneg_right hW ht.le
      _ ≤ _ := div_le_div_of_nonneg_left hWR htlR hr.tl_le
  have hV : coeff t≤(r.vd:ℝ) := hr.vd_le
  have hV0 : 0≤(r.vd:ℝ) := (coeff_nonneg _).trans hV
  unfold rowPay
  split_ifs with hpl
  · have hplR : (0:ℝ)<r.pl := by exact_mod_cast hpl
    have hden : (r.pl:ℝ)*(L:ℝ)≤p t*s :=
      mul_le_mul hr.pl_le hL hLR.le hp.le
    have hM : (3/2:ℝ)/(p t*s)≤(3/2)/((r.pl:ℝ)*(L:ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hplR hLR) hden
    apply le_trans _ (ru _)
    push_cast [Rat.cast_min]
    unfold kernel
    exact mul_le_mul hV (min_le_min hcap hM)
      (le_min (by positivity) (by positivity)) hV0
  · apply le_trans _ (ru _)
    push_cast
    unfold kernel
    exact mul_le_mul hV ((min_le_left _ _).trans hcap)
      (le_min (by positivity) (by positivity)) hV0

/-- All-depth literal D transport, simultaneously finite and none.
The only input guards are the actual cell containment conditions. -/
theorem actual_literal_D (a b N : ℚ) (U : Option ℚ)
    (m pivot : ℕ) (lam u s : ℝ)
    (ha : 0<a) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hl : 0<lam) (hs : 0<s) (hpiv : lam*(2:ℝ)^pivot=u)
    (hu0 : 1/2≤u) (hu1 : u≤1) (hN : 128≤(m:ℝ)*lam)
    (hW : ((m:ℝ)*lam)/s≤(countCeil U:ℝ))
    (hL : (scaleFloor N U:ℝ)≤s) (hL0 : 0<scaleFloor N U) :
    0≤(literalD a b N U:ℝ) ∧
      (lam^2/s)*jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
        (varShift (Nat.log 2 m+1) (Real.exp (-lam)))≤(literalD a b N U:ℝ) := by
  let n := (m:ℝ)*lam
  let d := Nat.log 2 m+1
  let L := scaleFloor N U
  let W := countCeil U
  let G := fun j => (rowPay (row a b j) W L:ℝ)
  have hn : 0≤n := by dsimp [n]; positivity
  have hLR : (0:ℝ)<L := by exact_mod_cast hL0
  have hd := pivot_depth m pivot lam u hl hN hpiv hu1
  have hmid (j : ℕ) : kernel n s (u*(2:ℝ)^j/4096)≤G j := by
    have hr := row_sound a b u j ha.le hau hub
    have htl : 0<(row a b j).tl := by
      change 0<a*((2:ℚ)^j/4096)
      positivity
    exact row_kernel_payment _ n s _ W L hn hs
      (by
        have : 0<u := by linarith only [hu0]
        positivity)
      hW hL hL0 htl hr
  have hG (j : ℕ) : 0≤G j :=
    (kernel_nonneg n s _ hn hs (by
      have : 0≤u := by linarith only [hu0]
      positivity)).trans (hmid j)
  have hfine (t : ℝ) (ht : 0≤t) : kernel n s t≤(3/(L:ℝ))*t^2 := by
    exact (kernel_fine n s t hn hs ht).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hLR hL) (sq_nonneg t))
  have hsum := dyadic_table_upper (fun i => kernel n s (lam*(2:ℝ)^i))
    G (kernel n s) pivot d 2 lam u (3/(L:ℝ)) 0 hl hpiv hu0 hu1 hd
    (by decide) (by decide) (by positivity) (by norm_num) (fun _ => rfl)
    (fun j _ => hG j) (fun j _ => hmid j) hfine
    (fun t ht => by rw [kernel_coarse n s t ht]; simp)
  have hpad : (3/(L:ℝ))*(1/4096:ℝ)^2/((2:ℝ)^2-1)≤(1/10^5:ℝ)/(L:ℝ) := by
    calc
      _ = (1/(4096:ℝ)^2)/(L:ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hLR.le
  have hD : (literalD a b N U:ℝ)=
      (∑ j ∈ range 19,G j)+(1/10^5:ℝ)/(L:ℝ) := by
    rw [literalD_eq]
    unfold tableD
    push_cast
    rw [sumQ_range]
  have hpay : (∑ i ∈ range d,kernel n s (lam*(2:ℝ)^i))≤(literalD a b N U:ℝ) := by
    rw [hD]
    have hs' : (∑ i ∈ range d,kernel n s (lam*(2:ℝ)^i)) ≤
        (∑ j ∈ range 19,G j)+(3/(L:ℝ))*(1/4096:ℝ)^2/((2:ℝ)^2-1) := by
      simpa only [mul_zero,zero_mul,add_zero] using hsum
    exact hs'.trans (add_le_add_right hpad _)
  have hnonneg : 0≤∑ i ∈ range d,kernel n s (lam*(2:ℝ)^i) :=
    Finset.sum_nonneg (fun _ _ => kernel_nonneg n s _ hn hs (by positivity))
  exact ⟨hnonneg.trans hpay,(actual_variance_kernel d m lam s hl hs).trans hpay⟩

/-- The actual hD of the signed Gaussian assembly, with precisely the
normalization of #422's base expression. No assumed variance shift. -/
theorem actual_hD_from_literal_table (a b N : ℚ) (U : Option ℚ)
    (m pivot : ℕ) (lam u : ℝ)
    (ha : 0<a) (hb : b≤1) (hau : (a:ℝ)≤u) (hub : u≤(b:ℝ))
    (hl : 0<lam) (hp : 3≤pivot) (hpiv : lam*(2:ℝ)^pivot=u)
    (hu0 : 1/2≤u) (hu1 : u≤1) (hN0 : 128≤N) (hN : (N:ℝ)≤(m:ℝ)*lam)
    (hU : ∀ U0, U=some U0 → (m:ℝ)*lam≤(U0:ℝ))
    (hv : 0<VlowerTable a b N) :
    jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
      (fun l => varShift (Nat.log 2 m+1) (Real.exp (-lam)) l/(V m lam))≤
      (literalD a b N U:ℝ)/((VlowerTable a b N:ℝ)*
        (match U with | none => 1 | some _ => (N:ℝ))) := by
  let n := (m:ℝ)*lam
  let d := Nat.log 2 m+1
  let z := Real.exp (-lam)
  let vl := (VlowerTable a b N:ℝ)
  let s : ℝ := match U with | none => n | some _ => 1
  let B : ℝ := match U with | none => 1 | some _ => (N:ℝ)
  have hN0R : (128:ℝ)≤N := by exact_mod_cast hN0
  have hn : 0<n := by dsimp [n]; linarith only [hN0R,hN]
  have hNpos : (0:ℝ)<N := by linarith only [hN0R]
  have hs : 0<s := by cases U <;> simp [s,hn]
  have hW : n/s≤(countCeil U:ℝ) := by
    cases U with
    | none => simp [s,countCeil,hn.ne']
    | some U0 => simpa [s,countCeil] using hU U0 rfl
  have hL : (scaleFloor N U:ℝ)≤s := by
    cases U <;> simp [s,scaleFloor,n,hN]
  have hL0 : 0<scaleFloor N U := by
    cases U with
    | none =>
      simp [scaleFloor]
      exact_mod_cast hNpos
    | some _ => simp [scaleFloor]
  have hD := actual_literal_D a b N U m pivot lam u s ha hau hub hl hs hpiv
    hu0 hu1 (hN0R.trans hN) hW hL hL0
  have hvl : 0<vl := by dsimp [vl]; exact_mod_cast hv
  have hvar := actual_table_reference_lower a b N pivot m lam u ha.le hb hau hub
    hl hp hpiv hu0 hu1 hN0 hN
  change n*vl≤lam^2*V m lam at hvar
  have hV : 0<V m lam := by
    by_contra! h
    exact (not_le_of_gt (mul_pos hn hvl))
      (hvar.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
  have hB : 0<B := by cases U <;> simp [B,hNpos]
  have hsB : s*B≤n := by cases U <;> simp [s,B,n,hN]
  have hden : 0<lam^2*V m lam := mul_pos (sq_pos_of_pos hl) hV
  have hratio : s/(lam^2*V m lam)≤1/(vl*B) := by
    apply (div_le_div_iff₀ hden (mul_pos hvl hB)).2
    nlinarith only [hvar,mul_le_mul_of_nonneg_right hsB hvl.le]
  have he : (fun l => varShift d z l/(V m lam))=
      (fun l => (1/(V m lam))*varShift d z l) := by funext l; ring
  change jointExpect d m m 0 z (fun l => varShift d z l/(V m lam))≤
    (literalD a b N U:ℝ)/(vl*B)
  rw [he,joint_scale d m m 0 le_rfl z (Real.exp_pos _).le]
  calc
    _ = ((lam^2/s)*jointExpect d m m 0 z (varShift d z))*
        (s/(lam^2*V m lam)) := by
      field_simp [hs.ne',hl.ne',hV.ne']
    _ ≤ (literalD a b N U:ℝ)*(s/(lam^2*V m lam)) :=
      mul_le_mul_of_nonneg_right hD.2 (by positivity)
    _ ≤ (literalD a b N U:ℝ)*(1/(vl*B)) :=
      mul_le_mul_of_nonneg_left hratio hD.1
    _ = _ := by ring

#print axioms actual_literal_D
#print axioms actual_hD_from_literal_table

end
end Swarm.BBFM7.LiteralVarianceTable
