import Swarm.Contributions.BBFM7BellmanSourceCountCore
import Swarm.Contributions.BBFM7BellmanExactBreakpoints

/-! Directed integer rounding of the literal Bellman row caps.
This connects the real row expression used by #480 to #507's
integer-only saturation certificate, without a rational count mesh. -/
namespace Swarm.BBFM7.AdaptiveBellmanRounding
open BellmanSourceCountCore
noncomputable section

local notation "G" => (BellmanExactBreakpoints.scale:ℝ)

lemma grid_pos : 0<G := by norm_num [BellmanExactBreakpoints.scale]
lemma grid_ne : G≠0 := ne_of_gt grid_pos

private lemma ratio_of_guard (a b q : ℕ) (hb : 0<b)
    (h : BellmanExactBreakpoints.scale*a ≤ q*b) :
    (a:ℝ)/b ≤ (q:ℝ)/G := by
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hh : G*(a:ℝ) ≤ (q:ℝ)*(b:ℝ) := by exact_mod_cast h
  apply (div_le_div_iff₀ hbR grid_pos).2
  simpa only [mul_comm (a:ℝ) G] using hh

/-- Directed upper rounding follows from the checked integer
cross-product guards, not equality to a computed ceiling. -/
theorem cap_coeff_round (Z w : ℕ) (s : BellmanExactBreakpoints.Row)
    (h : BellmanExactBreakpoints.RowOK Z w s) :
    let r := BellmanSourceCountCore.capRow ((Z:ℚ)/288) w
    (r.s:ℝ) ≤ (s.s:ℝ)/G ∧ (r.v:ℝ) ≤ (s.v:ℝ)/G ∧
    (r.c:ℝ) ≤ (s.c:ℝ)/G ∧ (r.b:ℝ) ≤ (s.b:ℝ)/G := by
  intro r
  let f : ℕ := if w=1 then 32 else 1
  let g : ℕ := if w=1 then 31 else 1
  let a := w*f*(288^w+Z^w)
  let b := g*288^w
  have hg : 0<g := by dsimp [g]; split <;> decide
  have hb : 0<b := Nat.mul_pos hg (pow_pos (by decide : 0<(288:ℕ)) w)
  have hgR : (g:ℝ)≠0 := by exact_mod_cast (ne_of_gt hg)
  have hf : (if w=1 then ((32/31:ℚ):ℝ) else 1)=(f:ℝ)/g := by
    by_cases h : w=1 <;> norm_num [f,g,h]
  have es : (r.s:ℝ)=(a:ℝ)/b := by
    by_cases hw : w=1
    · subst w
      norm_num [r,BellmanSourceCountCore.capRow,a,b,f,g]
      ring_nf
    · simp only [r,BellmanSourceCountCore.capRow,a,b,f,g,hw,ite_false]
      push_cast
      rw [div_pow]
      field_simp
  have ev : (r.v:ℝ)=((2*a:ℕ):ℝ)/b := by
    have h : (r.v:ℝ)=2*(r.s:ℝ) := by
      dsimp only [r,BellmanSourceCountCore.capRow]
      push_cast
      ring
    rw [h,es]
    push_cast
    ring
  have ec : (r.c:ℝ)=((2*Z^(w-1):ℕ):ℝ)/(288^(w-1):ℕ) := by
    dsimp only [r,BellmanSourceCountCore.capRow]
    push_cast
    rw [div_pow]
    field_simp
  have eb : (r.b:ℝ)=((2*w*Z^(2*w):ℕ):ℝ)/(288^(2*w):ℕ) := by
    dsimp only [r,BellmanSourceCountCore.capRow]
    push_cast
    rw [div_pow]
    field_simp

  have hs : BellmanExactBreakpoints.scale*a ≤ s.s*b := by
    simpa only [BellmanExactBreakpoints.RowOK,a,b,f,g,Nat.mul_assoc] using h.1
  have hv : BellmanExactBreakpoints.scale*(2*a) ≤ s.v*b := by
    simpa only [BellmanExactBreakpoints.RowOK,a,b,f,g,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h.2.1
  have hc : BellmanExactBreakpoints.scale*(2*Z^(w-1)) ≤ s.c*288^(w-1) := by
    simpa only [BellmanExactBreakpoints.RowOK,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h.2.2.1
  have hB : BellmanExactBreakpoints.scale*(2*w*Z^(2*w)) ≤ s.b*288^(2*w) := by
    simpa only [BellmanExactBreakpoints.RowOK,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h.2.2.2
  rw [es,ev,ec,eb]
  exact ⟨ratio_of_guard a b s.s hb hs,ratio_of_guard (2*a) b s.v hb hv,
    ratio_of_guard (2*Z^(w-1)) _ s.c (pow_pos (by decide) _) hc,
    ratio_of_guard (2*w*Z^(2*w)) _ s.b (pow_pos (by decide) _) hB⟩

def roundedRow (r : BellmanExactBreakpoints.Row) (N : ℝ) : RRow :=
  ⟨min ((r.s:ℝ)/G) (N*((r.c:ℝ)/G))+(r.b:ℝ)/G,
   min ((r.v:ℝ)/G) (N*((r.c:ℝ)/G))+2*((r.b:ℝ)/G), (r.b:ℝ)/G⟩

theorem cap_round (Z w : ℕ) (r : BellmanExactBreakpoints.Row) (N : ℝ)
    (hN : 0 ≤ N) (hr : BellmanExactBreakpoints.RowOK Z w r) :
    rowLE (realRow (capRow ((Z:ℚ)/288) w) N) (roundedRow r N) := by
  obtain ⟨hs,hv,hc,hb⟩ := cap_coeff_round Z w r hr
  have h := mul_le_mul_of_nonneg_left hc hN
  exact ⟨add_le_add (min_le_min hs h) hb,
    add_le_add (min_le_min hv h) (mul_le_mul_of_nonneg_left hb (by norm_num)),hb⟩

theorem rounded_rows (j : ℕ) (hj : j<10) (N : ℝ) (hN : 0 ≤ N) :
    List.Forall₂ rowLE
      ((rows ((BellmanExactBreakpoints.right j:ℚ)/288)).map (fun r => realRow r N))
      ((BellmanExactBreakpoints.rows j).map (fun r => roundedRow r N)) := by
  let Z := BellmanExactBreakpoints.right j
  have h (ws : List ℕ) (rs : List BellmanExactBreakpoints.Row)
      (hr : List.Forall₂ (BellmanExactBreakpoints.RowOK Z) ws rs) :
      List.Forall₂ rowLE ((ws.map (capRow ((Z:ℚ)/288))).map (fun r => realRow r N))
        (rs.map (fun r => roundedRow r N)) := by
    induction hr with
    | nil => exact .nil
    | @cons w r ws rs hr hs ih => exact .cons (cap_round Z w r N hN hr) ih
  exact h [1,2,4,8,16,32] _ (BellmanExactBreakpoints.row_guards j hj)

theorem rowLE_trans {a b c : RRow} (hab : rowLE a b) (hbc : rowLE b c) :
    rowLE a c := ⟨hab.1.trans hbc.1,hab.2.1.trans hbc.2.1,hab.2.2.trans hbc.2.2⟩

theorem list_rowLE_trans {xs ys zs : List RRow} (h : List.Forall₂ rowLE xs ys)
    (h' : List.Forall₂ rowLE ys zs) : List.Forall₂ rowLE xs zs := by
  induction h generalizing zs with
  | nil =>
    cases h'
    exact .nil
  | cons h hs ih =>
    cases h' with
    | cons h' ht => exact .cons (rowLE_trans h h') (ih ht)

private lemma scale_min (a b : ℝ) : G*min a b=min (G*a) (G*b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h grid_pos.le)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h grid_pos.le)]

private lemma scale_max (a : ℝ) : G*max 0 a=max 0 (G*a) := by
  by_cases h : 0 ≤ a
  · rw [max_eq_right h,max_eq_right (mul_nonneg grid_pos.le h)]
  · have h' := le_of_not_ge h
    rw [max_eq_left h',max_eq_left (mul_nonpos_of_nonneg_of_nonpos grid_pos.le h'),mul_zero]

private lemma cancel_scale (x : ℝ) : G*(x/G)=x := by
  calc
    _=x/G*G := mul_comm _ _
    _=x := div_mul_cancel₀ _ grid_ne

private lemma scale_mul_div (x y : ℝ) : G*(x*(y/G))=x*y := by
  calc
    _=x*(G*(y/G)) := by ring
    _=x*y := by rw [cancel_scale]

private lemma scale_u (r : BellmanExactBreakpoints.Row) (N : ℝ) :
    G*(roundedRow r N).u=BellmanExactBreakpoints.u r N := by
  simp only [roundedRow,BellmanExactBreakpoints.u,mul_add,scale_min,cancel_scale,scale_mul_div]
  rw [mul_comm N (r.c:ℝ)]

private lemma scale_v (r : BellmanExactBreakpoints.Row) (N : ℝ) :
    G*(roundedRow r N).v=BellmanExactBreakpoints.v r N := by
  simp only [roundedRow,BellmanExactBreakpoints.v,mul_add,scale_min,cancel_scale,scale_mul_div]
  rw [mul_comm N (r.c:ℝ)]

lemma scaled_sumU (rs : List BellmanExactBreakpoints.Row) (N : ℝ) :
    G*sumU (rs.map (fun r => roundedRow r N))=BellmanExactBreakpoints.sumU rs N := by
  induction rs with
  | nil => simp [sumU,BellmanExactBreakpoints.sumU]
  | cons r rs ih =>
    simp only [List.map_cons,sumU,BellmanExactBreakpoints.sumU,mul_add,scale_u,ih]

lemma scaled_sumB (rs : List BellmanExactBreakpoints.Row) (N : ℝ) :
    G*sumB (rs.map (fun r => roundedRow r N))=((rs.map BellmanExactBreakpoints.Row.b).sum:ℝ) := by
  induction rs with
  | nil => simp [sumB]
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,sumB,Nat.cast_add,mul_add,roundedRow,cancel_scale]
    rw [← ih]
    rfl

/-- Scaling by G squared identifies the exact same real signed
Bellman score; no change of distribution or score is hidden here. -/
theorem scaled_score (rs : List BellmanExactBreakpoints.Row) (N : ℝ) :
    G^2*score (rs.map (fun r => roundedRow r N)) 1=BellmanExactBreakpoints.score rs N := by
  induction rs with
  | nil => simp [score,BellmanExactBreakpoints.score]
  | cons r rs ih =>
    let y := (roundedRow r N).v+2*sumU (rs.map (fun r => roundedRow r N))-2*1
    have he : G*y=BellmanExactBreakpoints.v r N+
        2*BellmanExactBreakpoints.sumU rs N-2*G := by
      dsimp only [y]
      calc
        _=G*(roundedRow r N).v+2*(G*sumU (rs.map (fun r => roundedRow r N)))-2*G := by ring
        _=_ := by rw [scale_v,scaled_sumU]
    have hmax : G*max 0 y=max 0 (BellmanExactBreakpoints.v r N+
        2*BellmanExactBreakpoints.sumU rs N-2*G) := by rw [scale_max,he]
    change G^2*((roundedRow r N).u*max 0 y+score (rs.map (fun r => roundedRow r N)) 1)=
      BellmanExactBreakpoints.u r N*max 0 (BellmanExactBreakpoints.v r N+
        2*BellmanExactBreakpoints.sumU rs N-2*G)+BellmanExactBreakpoints.score rs N
    calc
      _=(G*(roundedRow r N).u)*(G*max 0 y)+G^2*score (rs.map (fun r => roundedRow r N)) 1 := by ring
      _=_ := by rw [scale_u,hmax,ih]

lemma scaled_total (rs : List BellmanExactBreakpoints.Row) (N : ℝ) :
    ((BellmanExactBreakpoints.baseScaled rs:ℝ)/G)^2+
      score (rs.map (fun r => roundedRow r N)) 1=
      BellmanExactBreakpoints.total rs N/G^2 := by
  unfold BellmanExactBreakpoints.total
  rw [←scaled_score rs N]
  rw [div_pow,add_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 grid_ne)]

lemma base_scaled_eq (rs : List BellmanExactBreakpoints.Row) (N : ℝ) :
    (BellmanExactBreakpoints.baseScaled rs:ℝ)/G=
      1+sumB (rs.map (fun r => roundedRow r N))+1/G := by
  have h := scaled_sumB rs N
  unfold BellmanExactBreakpoints.baseScaled
  push_cast
  apply (div_eq_iff grid_ne).2
  have hcast : (List.map Nat.cast (List.map BellmanExactBreakpoints.Row.b rs)).sum =
      ((List.map BellmanExactBreakpoints.Row.b rs).sum:ℝ) :=
    (Nat.cast_list_sum (List.map BellmanExactBreakpoints.Row.b rs)).symm
  rw [hcast,← h]
  rw [add_mul,add_mul,div_mul_cancel₀ 1 grid_ne]
  ring

lemma witness_pos (j : ℕ) (hj : j<10) : 0<BellmanExactBreakpoints.witness j := by
  interval_cases j <;> decide
lemma right_le (j : ℕ) (hj : j<10) : BellmanExactBreakpoints.right j ≤ 96 := by
  interval_cases j <;> decide

def D (j : ℕ) : ℝ := (BellmanExactBreakpoints.witness j:ℝ)/1000
lemma D_pos (j : ℕ) (hj : j<10) : 0<D j := by
  unfold D
  exact div_pos (by exact_mod_cast witness_pos j hj) (by norm_num)

theorem slope_eq (j : ℕ) (hj : j<10) :
    (BellmanExactBreakpoints.slope j:ℝ)/G^2+1/10^9=(D j)^2 := by
  have hw := witness_pos j hj
  have h1 : 1 ≤ 1000*(BellmanExactBreakpoints.witness j)^2 := by
    have h : 1 ≤ (BellmanExactBreakpoints.witness j)^2 := by
      have h' : 0<(BellmanExactBreakpoints.witness j)^2 := pow_pos hw _
      omega
    omega
  unfold BellmanExactBreakpoints.slope D
  rw [Nat.cast_mul,Nat.cast_sub h1]
  push_cast
  norm_num [BellmanExactBreakpoints.scale]
  all_goals ring

end
end Swarm.BBFM7.AdaptiveBellmanRounding
