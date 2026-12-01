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

/-- The exact integer ceiling used in the certificate rounds upward. -/
theorem ceil_mul_ge (a b : ℕ) (hb : 0<b) :
    a≤BellmanExactBreakpoints.ceilDiv a b*b := by
  have hr := Nat.mod_lt (a+b-1) hb
  have hh := Nat.mod_add_div (a+b-1) b
  have h : a≤b*((a+b-1)/b) := by omega
  unfold BellmanExactBreakpoints.ceilDiv
  simpa only [Nat.mul_comm b] using h

private lemma rounded_ratio (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(BellmanExactBreakpoints.ceilDiv (BellmanExactBreakpoints.scale*a) b:ℝ)/G := by
  have h := ceil_mul_ge (BellmanExactBreakpoints.scale*a) b hb
  have hbR : 0<(b:ℝ) := by exact_mod_cast hb
  have hh : G*(a:ℝ)≤(BellmanExactBreakpoints.ceilDiv (BellmanExactBreakpoints.scale*a) b:ℝ)*(b:ℝ) := by
    exact_mod_cast h
  apply (div_le_div_iff₀ hbR grid_pos).2
  simpa only [mul_comm (a:ℝ) G] using hh

/-- All four rational row coefficients are dominated by the actual
rounded integers in #507. No numerical witness is assumed. -/
theorem cap_coeff_round (Z w : ℕ) :
    let r := BellmanSourceCountCore.capRow ((Z:ℚ)/288) w
    let s := BellmanExactBreakpoints.capRow Z w
    (r.s:ℝ)≤(s.s:ℝ)/G ∧ (r.v:ℝ)≤(s.v:ℝ)/G ∧
    (r.c:ℝ)≤(s.c:ℝ)/G ∧ (r.b:ℝ)≤(s.b:ℝ)/G := by
  intro r s
  let f : ℕ := if w=1 then 32 else 1
  let g : ℕ := if w=1 then 31 else 1
  let a := w*f*(288^w+Z^w)
  let b := g*288^w
  have hg : 0<g := by dsimp [g]; split <;> decide
  have hb : 0<b := Nat.mul_pos hg (pow_pos (by decide : 0<(288:ℕ)) w)
  have hgR : (g:ℝ)≠0 := by exact_mod_cast (ne_of_gt hg)
  have hf : ((if w=1 then (32/31:ℚ) else 1):ℝ)=(f:ℝ)/g := by
    by_cases h : w=1 <;> norm_num [f,g,h]
  have es : (r.s:ℝ)=(a:ℝ)/b := by
    dsimp only [r,BellmanSourceCountCore.capRow,a,b]
    push_cast
    rw [hf,pow_div]
    field_simp [hgR]
    <;> ring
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
    rw [pow_div]
    ring
  have eb : (r.b:ℝ)=((2*w*Z^(2*w):ℕ):ℝ)/(288^(2*w):ℕ) := by
    dsimp only [r,BellmanSourceCountCore.capRow]
    push_cast
    rw [pow_div]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [es]
    simpa only [s,BellmanExactBreakpoints.capRow,a,b,f,g,Nat.mul_assoc]
      using rounded_ratio a b hb
  · rw [ev]
    simpa only [s,BellmanExactBreakpoints.capRow,a,b,f,g,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using rounded_ratio (2*a) b hb
  · rw [ec]
    simpa only [s,BellmanExactBreakpoints.capRow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using rounded_ratio (2*Z^(w-1)) (288^(w-1)) (pow_pos (by decide) _)
  · rw [eb]
    simpa only [s,BellmanExactBreakpoints.capRow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using rounded_ratio (2*w*Z^(2*w)) (288^(2*w)) (pow_pos (by decide) _)

def roundedRow (r : BellmanExactBreakpoints.Row) (N : ℝ) : RRow :=
  ⟨min ((r.s:ℝ)/G) (N*((r.c:ℝ)/G))+(r.b:ℝ)/G,
   min ((r.v:ℝ)/G) (N*((r.c:ℝ)/G))+2*((r.b:ℝ)/G), (r.b:ℝ)/G⟩

theorem cap_round (Z w : ℕ) (N : ℝ) (hN : 0≤N) :
    rowLE (realRow (capRow ((Z:ℚ)/288) w) N)
      (roundedRow (BellmanExactBreakpoints.capRow Z w) N) := by
  obtain ⟨hs,hv,hc,hb⟩ := cap_coeff_round Z w
  have h := mul_le_mul_of_nonneg_left hc hN
  exact ⟨add_le_add (min_le_min hs h) hb,
    add_le_add (min_le_min hv h) (mul_le_mul_of_nonneg_left hb (by norm_num)),
    hb⟩

theorem rounded_rows (Z : ℕ) (N : ℝ) (hN : 0≤N) :
    List.Forall₂ rowLE ((rows ((Z:ℚ)/288)).map (fun r => realRow r N))
      ((strides.map (BellmanExactBreakpoints.capRow Z)).map (fun r => roundedRow r N)) := by
  unfold rows
  generalize strides=ws
  induction ws with
  | nil => exact .nil
  | cons w ws ih => exact .cons (cap_round Z w N hN) ih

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
  by_cases h : 0≤a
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
    simp only [List.map_cons,List.sum_cons,sumB,Nat.cast_add,mul_add,roundedRow,cancel_scale,ih]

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
  field_simp [grid_ne]
  <;> ring

lemma base_scaled_eq (rs : List BellmanExactBreakpoints.Row) (N : ℝ) :
    (BellmanExactBreakpoints.baseScaled rs:ℝ)/G=
      1+sumB (rs.map (fun r => roundedRow r N))+1/G := by
  have h := scaled_sumB rs N
  unfold BellmanExactBreakpoints.baseScaled
  push_cast
  apply (div_eq_iff grid_ne).2
  calc
    _=G+G*sumB (rs.map (fun r => roundedRow r N))+1 := by rw [h]
    _=_ := by field_simp [grid_ne]; ring

lemma witness_pos (j : ℕ) (hj : j<10) : 0<BellmanExactBreakpoints.witness j := by
  interval_cases j <;> decide
lemma right_le (j : ℕ) (hj : j<10) : BellmanExactBreakpoints.right j≤96 := by
  interval_cases j <;> decide

def D (j : ℕ) : ℝ := (BellmanExactBreakpoints.witness j:ℝ)/1000
lemma D_pos (j : ℕ) (hj : j<10) : 0<D j := by
  unfold D
  exact div_pos (by exact_mod_cast witness_pos j hj) (by norm_num)

theorem slope_eq (j : ℕ) (hj : j<10) :
    (BellmanExactBreakpoints.slope j:ℝ)/G^2+1/10^9=(D j)^2 := by
  have hw := witness_pos j hj
  have h1 : 1≤1000*(BellmanExactBreakpoints.witness j)^2 := by
    have h : 1≤(BellmanExactBreakpoints.witness j)^2 := by
      have h' : 0<(BellmanExactBreakpoints.witness j)^2 := pow_pos hw _
      omega
    omega
  unfold BellmanExactBreakpoints.slope D
  rw [Nat.cast_mul,Nat.cast_sub h1]
  push_cast
  norm_num [BellmanExactBreakpoints.scale]
  ring

end
end Swarm.BBFM7.AdaptiveBellmanRounding
