import Swarm.Contributions.BBFM7AdaptiveReplayStaged

/-! Witness-staged algebraic lower bound for the unmodified #422 directed
scalar replay evaluator (`DirectedScalarReplay.margin`).

Nothing in `DirectedScalarReplay.margin`, `adaptiveEdges`, `adaptiveAccepted`,
or the strict `9/500` acceptance threshold is weakened or replaced. Instead,
this module proves pure rational monotonicity and `min`/single-witness upper
bounds (`dominator_min_le`, `reward_le_pickRow`, `down_mono`, `up_mono`,
`sqrtUp_mono`) so that each adaptive cell can be kernel-checked in Lean without
redundant `dominator` cuts, full 10-row `reward` sweeps, or call-by-name `let`
recomputation. -/

namespace Swarm.BBFM7.DirectedScalarReplay

set_option maxHeartbeats 400000

private lemma grid_pos : (0 : ℚ) < grid := by
  norm_num [grid]

theorem down_mono {x y : ℚ} (h : x ≤ y) : down x ≤ down y := by
  unfold down
  apply div_le_div_of_nonneg_right _ grid_pos.le
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right h grid_pos.le)

theorem up_mono {x y : ℚ} (h : x ≤ y) : up x ≤ up y := by
  unfold up
  exact neg_le_neg (down_mono (neg_le_neg h))

theorem sqrtDown_nonneg (x : ℚ) : 0 ≤ sqrtDown x := by
  unfold sqrtDown
  exact div_nonneg (Nat.cast_nonneg _) grid_pos.le

theorem sqrtUp_nonneg (x : ℚ) : 0 ≤ sqrtUp x := by
  unfold sqrtUp
  have h1 : (0 : ℚ) ≤ 1 / (grid : ℚ) := div_nonneg zero_le_one grid_pos.le
  linarith only [sqrtDown_nonneg x, h1]

theorem sqrtDown_mono {x y : ℚ} (h : x ≤ y) : sqrtDown x ≤ sqrtDown y := by
  unfold sqrtDown
  apply div_le_div_of_nonneg_right _ grid_pos.le
  have hnat : x.num.toNat * grid * grid / x.den ≤ y.num.toNat * grid * grid / y.den := by
    by_cases hx : x ≤ 0
    · have hxn : x.num ≤ 0 := Rat.num_nonpos.mpr hx
      have h0 : x.num.toNat = 0 := Int.toNat_of_nonpos hxn
      simp [h0]
    · have hx : 0 < x := lt_of_not_ge hx
      have hy : 0 < y := hx.trans_le h
      have hx0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx.le
      have hy0 : 0 ≤ y.num := Rat.num_nonneg.mpr hy.le
      have hxd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
      have hyd : (0 : ℚ) < y.den := by exact_mod_cast y.den_pos
      have hxq : (x.num.toNat : ℚ) / (x.den : ℚ) = x := by
        rw [show (x.num.toNat : ℚ) = (x.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hx0]
        exact Rat.num_div_den x
      have hyq : (y.num.toNat : ℚ) / (y.den : ℚ) = y := by
        rw [show (y.num.toNat : ℚ) = (y.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hy0]
        exact Rat.num_div_den y
      have hdiv : (x.num.toNat : ℚ) / (x.den : ℚ) ≤ (y.num.toNat : ℚ) / (y.den : ℚ) := by
        rwa [hxq, hyq]
      have hmulQ : (x.num.toNat : ℚ) * (y.den : ℚ) ≤ (y.num.toNat : ℚ) * (x.den : ℚ) :=
        (div_le_div_iff₀ hxd hyd).mp hdiv
      have hmulN : x.num.toNat * y.den ≤ y.num.toNat * x.den := by
        exact_mod_cast hmulQ
      have hstep1 : x.num.toNat * grid * grid / x.den * x.den * y.den ≤
          x.num.toNat * grid * grid * y.den :=
        Nat.mul_le_mul_right y.den (Nat.div_mul_le_self (x.num.toNat * grid * grid) x.den)
      have hstep2 : x.num.toNat * grid * grid * y.den ≤
          y.num.toNat * grid * grid * x.den := by
        calc
          x.num.toNat * grid * grid * y.den = (x.num.toNat * y.den) * (grid * grid) := by ring
          _ ≤ (y.num.toNat * x.den) * (grid * grid) := Nat.mul_le_mul_right _ hmulN
          _ = y.num.toNat * grid * grid * x.den := by ring
      have hstep3 : x.num.toNat * grid * grid / x.den * y.den * x.den ≤
          y.num.toNat * grid * grid * x.den := by
        have heq : x.num.toNat * grid * grid / x.den * y.den * x.den =
            x.num.toNat * grid * grid / x.den * x.den * y.den := by ring
        rw [heq]
        exact hstep1.trans hstep2
      exact (Nat.le_div_iff_mul_le y.den_pos).mpr
        (Nat.le_of_mul_le_mul_right hstep3 x.den_pos)
  exact_mod_cast Nat.sqrt_le_sqrt hnat

theorem sqrtUp_mono {x y : ℚ} (h : x ≤ y) : sqrtUp x ≤ sqrtUp y := by
  unfold sqrtUp
  linarith only [sqrtDown_mono h]

private lemma foldl_add_shift (xs : List ℚ) (a : ℚ) :
    xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + x), ih x, add_assoc]

private lemma sumQ_nil : sumQ [] = 0 := rfl

private lemma sumQ_cons (x : ℚ) (xs : List ℚ) : sumQ (x :: xs) = x + sumQ xs := by
  unfold sumQ
  simp only [List.foldl_cons, zero_add]
  exact foldl_add_shift xs x

private lemma sumQ_nonneg (xs : List ℚ) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ sumQ xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [sumQ_cons]
    exact add_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma sumQ_le_of_forall₂ {xs ys : List ℚ} (h : List.Forall₂ (· ≤ ·) xs ys) :
    sumQ xs ≤ sumQ ys := by
  induction h with
  | nil => exact le_rfl
  | cons hxy _ ih =>
    rw [sumQ_cons, sumQ_cons]
    exact add_le_add hxy ih

private lemma expBox_snd_nonneg (x : ℚ) : 0 ≤ (expBox x).2 := by
  unfold expBox
  split_ifs
  · norm_num
  · exact div_nonneg (Nat.cast_nonneg _) grid_pos.le

private lemma Cbound_nonneg (r : Row) : 0 ≤ Cbound r := by
  unfold Cbound
  apply le_min (by norm_num)
  have h1 := expBox_snd_nonneg (r.tl / 2)
  have h2 := expBox_snd_nonneg r.tl
  linarith only [h1, h2]

private lemma coarseNorm_nonneg (r : Row) (N : ℚ) (first : Bool)
    (hac : 0 ≤ r.ac) (htu : 0 ≤ r.tu) : 0 ≤ coarseNorm r N first := by
  unfold coarseNorm
  dsimp only
  set C := if first then min (Cbound r) (3 / 2) else Cbound r
  have hC : 0 ≤ C := by
    dsimp [C]
    cases first
    · exact Cbound_nonneg r
    · exact le_min (Cbound_nonneg r) (by norm_num)
  have hsd := sqrtDown_nonneg N
  have hsu1 := sqrtUp_nonneg (r.tu * (expBox r.tl).2)
  have hans : 0 ≤ min (up (2 * r.tu * C / sqrtDown N)) (up (3 * sqrtUp (r.tu * (expBox r.tl).2))) := by
    apply le_min
    · exact (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) htu) hC) hsd).trans (le_up _)
    · exact (mul_nonneg (by norm_num) hsu1).trans (le_up _)
  by_cases hpl : r.pl > 0
  · rw [ite_eq_left hpl]
    apply le_min hans
    apply le_min
    · exact (div_nonneg (mul_nonneg hac hC) (mul_nonneg hpl.le hsd)).trans (le_up _)
    · exact (mul_nonneg hac (sqrtUp_nonneg _)).trans (le_up _)
  · rw [ite_eq_right hpl]
    exact hans

def domMin (rs : List Row) (N : ℚ) (U : Option ℚ) : ℚ × ℚ × ℚ :=
  ((List.range 4).map (fun i => dominator rs N (i + 1) 4 U)).foldl
    (fun (a, n, p) (x, y, z) => (min a x, min n y, min p z))
    (dominator rs N 1 4 U)

theorem dominator_fst_nonneg (rs : List Row) (N : ℚ) (cut : ℕ) (S : ℚ) (U : Option ℚ)
    (hrows : ∀ r ∈ rs, 0 ≤ r.ac ∧ 0 ≤ r.tu) :
    0 ≤ (dominator rs N cut S U).1 := by
  unfold dominator
  dsimp only
  cases U with
  | some u =>
    dsimp only
    exact add_nonneg (sqrtUp_nonneg _) (by norm_num)
  | none =>
    dsimp only
    apply le_trans _ (le_up _)
    apply add_nonneg
    · apply div_nonneg _ (sqrtDown_nonneg N)
      apply add_nonneg (sqrtUp_nonneg _)
      apply add_nonneg (by norm_num)
      apply mul_nonneg (by norm_num)
      apply sumQ_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact div_nonneg (hrows r (List.mem_filter.mp hr).1).1 (by positivity)
    · apply add_nonneg (by norm_num)
      apply sumQ_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      have hrm := hrows r (List.mem_filter.mp hr).1
      exact coarseNorm_nonneg r N false hrm.1 hrm.2

theorem domMin_fst_nonneg (rs : List Row) (N : ℚ) (U : Option ℚ)
    (hrows : ∀ r ∈ rs, 0 ≤ r.ac ∧ 0 ≤ r.tu) :
    0 ≤ (domMin rs N U).1 := by
  unfold domMin
  simp only [List.range_succ, List.range_zero]
  have h1 := dominator_fst_nonneg rs N 1 4 U hrows
  have h2 := dominator_fst_nonneg rs N 2 4 U hrows
  have h3 := dominator_fst_nonneg rs N 3 4 U hrows
  have h4 := dominator_fst_nonneg rs N 4 4 U hrows
  exact le_min (le_min (le_min (le_min h1 h1) h2) h3) h4

theorem domMin_le (rs : List Row) (N : ℚ) (U : Option ℚ) (c : ℕ)
    (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    (domMin rs N U).1 ≤ (dominator rs N c 4 U).1 ∧
    (domMin rs N U).2.1 ≤ (dominator rs N c 4 U).2.1 ∧
    (domMin rs N U).2.2 ≤ (dominator rs N c 4 U).2.2 := by
  unfold domMin
  simp only [List.range_succ, List.range_zero]
  interval_cases c
  · exact ⟨((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
           ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
           ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))⟩
  · exact ⟨((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
           ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
           ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
  · exact ⟨((min_le_left _ _).trans (min_le_right _ _)),
           ((min_le_left _ _).trans (min_le_right _ _)),
           ((min_le_left _ _).trans (min_le_right _ _))⟩
  · exact ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _⟩

def pickGroup (B : Option ℚ) (r : Row) : Option Group :=
  if r.j < 9 then none else
    match B with
    | none => some ⟨r, down (2 * r.vl), down (4 * r.v2l)⟩
    | some b =>
      if b * r.tu > 2 then none else
        some ⟨r, down (2 * r.vl * (sinc (b * r.tu / 2)) ^ 2),
          down (4 * r.v2l * (sinc (b * r.tu)) ^ 2)⟩

lemma groups_eq_filterMap_pickGroup (rs : List Row) (B : Option ℚ) :
    groups rs B = rs.filterMap (pickGroup B) := by
  unfold groups
  apply congrArg (rs.filterMap)
  funext r
  unfold pickGroup
  cases B <;> rfl

def rewardStep (N a : ℚ) (b : Option ℚ) (d : ℚ) (r : ℕ) (vu : ℚ) (power : ℕ) (J : ℚ)
    (ans : ℚ) (x : Group) : ℚ :=
  let diff := max 0 (x.o - x.g)
  let m0 := N / x.row.tu - 1
  let f := if x.row.pl = 0 then 1 else min 1 (up ((3 / 2) / (x.row.pl * m0)))
  let c := down ((power : ℚ) * x.row.tl * diff * (1 - x.row.tu / N) / (2 * vu))
  if diff > 0 ∧ c > 0 ∧ f < 1 then
    min ans (up (f * J + (1 - f) * moment (d + c) a b r))
  else ans

def rewardOne (N a : ℚ) (b : Option ℚ) (d : ℚ) (r : ℕ) (vu : ℚ) (power : ℕ) (J : ℚ)
    (x : Group) : ℚ :=
  let diff := max 0 (x.o - x.g)
  let m0 := N / x.row.tu - 1
  let f := if x.row.pl = 0 then 1 else min 1 (up ((3 / 2) / (x.row.pl * m0)))
  let c := down ((power : ℚ) * x.row.tl * diff * (1 - x.row.tu / N) / (2 * vu))
  if diff > 0 ∧ c > 0 ∧ f < 1 then
    up (f * J + (1 - f) * moment (d + c) a b r)
  else J

def rewardPickRow (rs : List Row) (B : Option ℚ) (N a : ℚ) (b : Option ℚ) (d : ℚ)
    (r : ℕ) (vu : ℚ) (power : ℕ) (J : ℚ) (rowIdx : Option ℕ) : ℚ :=
  match rowIdx with
  | none => J
  | some j =>
    match rs[j]? with
    | none => J
    | some rw =>
      match pickGroup B rw with
      | none => J
      | some x => rewardOne N a b d r vu power J x

private lemma rewardStep_le_left (N a : ℚ) (b : Option ℚ) (d : ℚ) (r : ℕ) (vu : ℚ)
    (power : ℕ) (J ans : ℚ) (x : Group) :
    rewardStep N a b d r vu power J ans x ≤ ans := by
  unfold rewardStep
  dsimp only
  set diff := max 0 (x.o - x.g)
  set m0 := N / x.row.tu - 1
  set f := if x.row.pl = 0 then 1 else min 1 (up ((3 / 2) / (x.row.pl * m0)))
  set c := down ((power : ℚ) * x.row.tl * diff * (1 - x.row.tu / N) / (2 * vu))
  by_cases hc : diff > 0 ∧ c > 0 ∧ f < 1
  · rw [ite_eq_left hc]
    exact min_le_left _ _
  · rw [ite_eq_right hc]

private lemma rewardStep_le_one (N a : ℚ) (b : Option ℚ) (d : ℚ) (r : ℕ) (vu : ℚ)
    (power : ℕ) (J ans : ℚ) (x : Group) (h : ans ≤ J) :
    rewardStep N a b d r vu power J ans x ≤ rewardOne N a b d r vu power J x := by
  unfold rewardStep rewardOne
  dsimp only
  set diff := max 0 (x.o - x.g)
  set m0 := N / x.row.tu - 1
  set f := if x.row.pl = 0 then 1 else min 1 (up ((3 / 2) / (x.row.pl * m0)))
  set c := down ((power : ℚ) * x.row.tl * diff * (1 - x.row.tu / N) / (2 * vu))
  by_cases hc : diff > 0 ∧ c > 0 ∧ f < 1
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact min_le_right _ _
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact h

private lemma foldl_rewardStep_le_init (gs : List Group) (N a : ℚ) (b : Option ℚ) (d : ℚ)
    (r : ℕ) (vu : ℚ) (power : ℕ) (J ans : ℚ) :
    gs.foldl (rewardStep N a b d r vu power J) ans ≤ ans := by
  induction gs generalizing ans with
  | nil => exact le_rfl
  | cons x gs ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (rewardStep_le_left N a b d r vu power J ans x)

private lemma foldl_rewardStep_le_mem (gs : List Group) (N a : ℚ) (b : Option ℚ) (d : ℚ)
    (r : ℕ) (vu : ℚ) (power : ℕ) (J ans : ℚ) (x : Group) (hx : x ∈ gs) (hans : ans ≤ J) :
    gs.foldl (rewardStep N a b d r vu power J) ans ≤ rewardOne N a b d r vu power J x := by
  induction gs generalizing ans with
  | nil => cases hx
  | cons y gs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with hxy | hmem
    · subst hxy
      exact (foldl_rewardStep_le_init gs N a b d r vu power J _).trans
        (rewardStep_le_one N a b d r vu power J ans x hans)
    · exact ih _ hmem ((rewardStep_le_left N a b d r vu power J ans y).trans hans)

theorem reward_le_pickRow (rs : List Row) (B : Option ℚ) (N a : ℚ) (b : Option ℚ) (d : ℚ)
    (r : ℕ) (vu : ℚ) (power : ℕ) (J : ℚ) (hJ : moment d a b r = J) (rowIdx : Option ℕ) :
    reward (groups rs B) N a b d r vu power ≤
      rewardPickRow rs B N a b d r vu power J rowIdx := by
  have hrew : reward (groups rs B) N a b d r vu power =
      (groups rs B).foldl (rewardStep N a b d r vu power J) J := by
    subst hJ
    rfl
  rw [hrew]
  cases rowIdx with
  | none =>
    exact foldl_rewardStep_le_init (groups rs B) N a b d r vu power J J
  | some j =>
    dsimp only [rewardPickRow]
    cases hget : rs[j]? with
    | none =>
      dsimp only
      exact foldl_rewardStep_le_init (groups rs B) N a b d r vu power J J
    | some rw =>
      dsimp only
      cases hpick : pickGroup B rw with
      | none =>
        dsimp only
        exact foldl_rewardStep_le_init (groups rs B) N a b d r vu power J J
      | some x =>
        dsimp only
        have hmem : x ∈ groups rs B := by
          rw [groups_eq_filterMap_pickGroup]
          exact List.mem_filterMap.mpr ⟨rw, List.mem_of_getElem? hget, hpick⟩
        exact foldl_rewardStep_le_mem (groups rs B) N a b d r vu power J J x hmem le_rfl

/-- Exact breakpoints for the 8 distinct low-arc upper endpoints. -/
def lowBus : List ℚ :=
  (List.range 8).map (fun k : ℕ => (9 / 32 : ℚ) * ((k + 1 : ℕ) : ℚ) / 8)

/-- Exact breakpoints `5/16, 6/16, ..., 32/16` for the 28 distinct middle-arc upper endpoints. -/
def midBus : List ℚ :=
  (List.range 28).map (fun k : ℕ => ((k + 5 : ℕ) : ℚ) / 16)

private lemma low_bu_list_eq :
    (List.range 9).map (fun i : ℕ => min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8)) =
      lowBus ++ [9 / 32] := by
  decide +kernel

private lemma low_bu_last : lowBus.getD 7 0 = 9 / 32 := by
  decide +kernel

private lemma low_bu_getD (i : ℕ) (hi : i < 9) :
    min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8) =
      lowBus.getD (min i 7) 0 := by
  interval_cases i <;> decide +kernel

private lemma mid_slabs_eq :
    (9 / 32 : ℚ) :: ((List.range 33).map (fun i => (i : ℚ) / 16)).filter
      (fun s => decide (s > (9 / 32 : ℚ))) =
      (9 / 32 : ℚ) :: midBus := by
  decide +kernel

private lemma mid_guard_bus_eq :
    ((9 / 32 : ℚ) :: midBus).map
      (fun s => if s = (9 / 32 : ℚ) then (5 / 16 : ℚ) else min 2 (s + 1 / 16)) =
      midBus ++ [2] := by
  decide +kernel

private lemma mid_bu_last : midBus.getD 27 0 = 2 := by
  decide +kernel

private lemma mid_zip_eq :
    (((9 / 32 : ℚ) :: midBus).zip (((9 / 32 : ℚ) :: midBus).drop 1 ++ [2])) =
      ((9 / 32 : ℚ) :: midBus).zip (midBus ++ [2]) := by
  rfl

structure LowSlabW where
  cc : ℚ
  idx6 : Option ℕ
  idx8 : Option ℕ
  useAp : Bool
  idx26 : Option ℕ
  w6 : ℚ
  w8 : ℚ
  ep : ℚ

structure CellWitness where
  vl : ℚ
  vu : ℚ
  amin : ℚ
  B3 : ℚ
  B4 : ℚ
  D : ℚ
  smin : ℚ
  smax : Option ℚ
  sqrtN : ℚ
  c1 : ℕ
  d1 : ℚ × ℚ × ℚ
  c2 : Option ℕ
  d2 : ℚ × ℚ × ℚ
  use2A : Bool
  use2An : Bool
  use2Ap : Bool
  dLow : List ℚ
  dMid : List ℚ
  useWhole : Bool
  wholeJ6 : ℚ
  wholeIdx6 : Option ℕ
  wholeIdx8 : Option ℕ
  lowSlabs : List LowSlabW
  e6 : ℚ
  e8 : ℚ
  ep : ℚ
  midPicks : List (Option ℕ)
  t2 : ℚ
  idxRef2 : Option ℕ
  idxRef4 : Option ℕ
  ref : ℚ

def witnessA (w : CellWitness) : ℚ := if w.use2A then w.d2.1 else w.d1.1
def witnessAn (w : CellWitness) : ℚ := if w.use2An then w.d2.2.1 else w.d1.2.1
def witnessAp (w : CellWitness) : ℚ := if w.use2Ap then w.d2.2.2 else w.d1.2.2

def checkPrep (rs : List Row) (N : ℚ) (U : Option ℚ) (w : CellWitness) : Bool :=
  let vl := sumQ ((rs.filter (fun r => r.j ≥ 9)).map
    (fun r => down (2 * r.tl * r.vl * (1 - r.tu / N))))
  let vu := sumQ (rs.map (fun r => up (2 * r.tu * r.vh))) + 1 / 8192 + 1 / 10 ^ 8
  let g0 := groups rs none
  let amin := match U with
    | none => down (2 * damp g0 N 0 vu)
    | some _ => down (sumQ (g0.map (fun x =>
        down (x.row.tl * min x.o x.g * (1 - x.row.tu / N)))) / vu)
  let B3 := sumQ (rs.map Row.b3) + 1 / 10 ^ 6
  let B4 := sumQ (rs.map Row.b4) + 1 / 10 ^ 6
  let D := sumQ (rs.map (fun r =>
    let cap := match U with
      | none => 1 / r.tl
      | some u => u / r.tl
    let cap := if r.pl > 0 then min cap
      (match U with | none => (3 / 2) / (r.pl * N) | some _ => (3 / 2) / r.pl) else cap
    up (r.vd * cap))) +
      (match U with | none => (1 / 10 ^ 5) / N | some _ => 1 / 10 ^ 5)
  (vl == w.vl) && (vu == w.vu) && (amin == w.amin) &&
  (B3 == w.B3) && (B4 == w.B4) && (D == w.D) &&
  (sqrtDown (N * w.vl) == w.smin) &&
  (U.map (fun u => sqrtUp (u * w.vu)) == w.smax) &&
  (sqrtDown N == w.sqrtN) &&
  decide (1 < w.vl) && decide (w.vu < 25 / 16) && decide (16 / 25 ≤ w.amin) &&
  decide (0 < N) && decide (0 ≤ w.B3) && decide (0 ≤ w.B4) &&
  (match U with | none => decide (0 < w.sqrtN) | some _ => true) &&
  rs.all (fun r => decide (0 ≤ r.ac ∧ 0 ≤ r.tu))

def checkDom (rs : List Row) (N : ℚ) (U : Option ℚ) (w : CellWitness) : Bool :=
  let ok1 := decide (1 ≤ w.c1 ∧ w.c1 ≤ 4) && (dominator rs N w.c1 4 U == w.d1)
  let ok2 := match w.c2 with
    | none => (!w.use2A) && (!w.use2An) && (!w.use2Ap)
    | some c => decide (1 ≤ c ∧ c ≤ 4) && (dominator rs N c 4 U == w.d2)
  ok1 && ok2 && decide (0 ≤ witnessAp w)

def checkDamps (rs : List Row) (N : ℚ) (w : CellWitness) : Bool :=
  (lowBus.map (fun bu => damp (groups rs (some bu)) N 2 w.vu) == w.dLow) &&
  (midBus.map (fun bu => damp (groups rs (some bu)) N 0 w.vu) == w.dMid) &&
  w.dLow.all (fun d => decide (0 < d)) &&
  w.dMid.all (fun d => decide (0 < d))

def checkLowSlab (rs : List Row) (N : ℚ) (w : CellWitness) (i : ℕ) (sl : LowSlabW) : Bool :=
  let B : ℚ := 9 / 32
  let al := B * (i : ℚ) / 8
  let bu := min B (B * ((i + 1 : ℕ) : ℚ) / 8)
  let d := w.dLow.getD (min i 7) 0
  let aa := al * w.smin
  let bb := if i < 8 then some (bu * w.smin) else w.smax.map (B * ·)
  let An' := witnessAn w
  let Ap' := witnessAp w
  decide (0 ≤ sl.cc) &&
  (moment d aa bb 6 == sl.cc) &&
  (rewardPickRow rs (some bu) N aa bb d 6 w.vu 1 sl.cc sl.idx6 == sl.w6) &&
  (rewardPickRow rs (some bu) N aa bb d 8 w.vu 1 (moment d aa bb 8) sl.idx8 == sl.w8) &&
  (if sl.useAp then
    up (Ap' * sqrtUp (sl.cc * rewardPickRow rs (some bu) N aa bb d 6 w.vu 2 sl.cc sl.idx26)) == sl.ep
   else
    up (An' * sl.cc) == sl.ep)

def checkLow (rs : List Row) (N : ℚ) (w : CellWitness) : Bool :=
  let B : ℚ := 9 / 32
  if w.useWhole then
    let d := w.dLow.getD 7 0
    let bb := w.smax.map (B * ·)
    decide (0 ≤ w.wholeJ6) &&
    (moment d 0 bb 6 == w.wholeJ6) &&
    (rewardPickRow rs (some B) N 0 bb d 6 w.vu 1 w.wholeJ6 w.wholeIdx6 == w.e6) &&
    (rewardPickRow rs (some B) N 0 bb d 8 w.vu 1 (moment d 0 bb 8) w.wholeIdx8 == w.e8) &&
    (up (witnessAn w * w.wholeJ6) == w.ep)
  else
    (w.lowSlabs.length == 9) &&
    ((List.range 9).all (fun i =>
      match w.lowSlabs[i]? with
      | none => false
      | some sl => checkLowSlab rs N w i sl)) &&
    (sumQ (w.lowSlabs.map LowSlabW.w6) == w.e6) &&
    (sumQ (w.lowSlabs.map LowSlabW.w8) == w.e8) &&
    (sumQ (w.lowSlabs.map LowSlabW.ep) == w.ep)

def midTermPick (rs : List Row) (N : ℚ) (w : CellWitness)
    (al bu dd : ℚ) (pk : Option ℕ) : ℚ :=
  let aa := al * w.smin
  let bb := if al < 2 then some (bu * w.smin) else w.smax.map (2 * ·)
  rewardPickRow rs (some bu) N aa bb dd 2 w.vu 1 (moment dd aa bb 2) pk

def midTriples (w : CellWitness) : List ((ℚ × ℚ) × ℚ × Option ℕ) :=
  let pairs := ((9 / 32 : ℚ) :: midBus).zip (midBus ++ [2])
  let damps := w.dMid ++ [w.dMid.getD 27 0]
  let picks := (List.range 29).map (fun k => w.midPicks.getD k none)
  pairs.zip (damps.zip picks)

def checkMid (rs : List Row) (N : ℚ) (w : CellWitness) : Bool :=
  let t2sum := sumQ ((midTriples w).map (fun ((al, bu), (dd, pk)) =>
    midTermPick rs N w al bu dd pk))
  let t2tot := t2sum + tailExp2 (w.sqrtN / 25) (2 * w.smin) + 2 * tailExp2 (w.sqrtN / 80) (8 * w.smin)
  t2tot == w.t2

def checkRef (rs : List Row) (N : ℚ) (w : CellWitness) : Bool :=
  let s0 := (9 / 32 : ℚ) * w.smin
  let d := w.amin / 2
  let r2 := rewardPickRow rs none N s0 none d 2 w.vu 1 (moment d s0 none 2) w.idxRef2
  let r4 := rewardPickRow rs none N 0 none d 4 w.vu 1 (moment d 0 none 4) w.idxRef4
  up (r2 + r4 / (768 * N * w.vl)) == w.ref

def checkFinal (N : ℚ) (U : Option ℚ) (w : CellWitness) : Bool :=
  let normN := match U with | none => 1 | some _ => N
  let A' := witnessA w
  let base' := 1 - (3 / 2) * w.D / (w.vl * normN) - (13 / 5) * A' * A' / (w.vl * normN)
  let G' := down ((1253 / 1000) * base')
  let err' := up (w.B4 * w.e6 / (24 * w.vl * w.vl * N) +
    w.B3 * w.B3 * w.e8 / (72 * w.vl ^ 3 * N) +
    w.B3 * w.ep / (6 * w.vl * w.vl * (match U with | none => w.sqrtN | some _ => N)))
  decide (0 < base') && decide ((9 / 500 : ℚ) < down (G' - err' - w.t2 - w.ref))

private lemma getD_map_eq {α β : Type*} [Inhabited α] [Inhabited β]
    (f : α → β) (xs : List α) (i : ℕ) (hi : i < xs.length) (da : α) (db : β) :
    (xs.map f).getD i db = f (xs.getD i da) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private lemma low_fold_step_le
    (f : ℕ → ℚ × ℚ × ℚ) (g : ℕ → ℚ × ℚ × ℚ) (n : ℕ)
    (h : ∀ i < n, (f i).1 ≤ (g i).1 ∧ (f i).2.1 ≤ (g i).2.1 ∧ (f i).2.2 ≤ (g i).2.2) :
    let pf := (List.range n).foldl (fun (a, b, c) i => (a + (f i).1, b + (f i).2.1, c + (f i).2.2)) (0, 0, 0)
    let pg := (List.range n).foldl (fun (a, b, c) i => (a + (g i).1, b + (g i).2.1, c + (g i).2.2)) (0, 0, 0)
    pf.1 ≤ pg.1 ∧ pf.2.1 ≤ pg.2.1 ∧ pf.2.2 ≤ pg.2.2 := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hcur := h n (Nat.lt_succ_self n)
    exact ⟨add_le_add hprev.1 hcur.1, add_le_add hprev.2.1 hcur.2.1, add_le_add hprev.2.2 hcur.2.2⟩

private instance : Inhabited LowSlabW := ⟨⟨0, none, none, false, none, 0, 0, 0⟩⟩

private lemma low_fold_sumQ (ls : List LowSlabW) :
    (List.range ls.length).foldl
      (fun (a, b, c) i =>
        let sl := ls[i]!
        (a + sl.w6, b + sl.w8, c + sl.ep)) (0, 0, 0) =
      (sumQ (ls.map LowSlabW.w6), sumQ (ls.map LowSlabW.w8), sumQ (ls.map LowSlabW.ep)) := by
  have aux : ∀ (k : ℕ) (hk : k ≤ ls.length),
      (List.range k).foldl
        (fun (a, b, c) i =>
          let sl := ls[i]!
          (a + sl.w6, b + sl.w8, c + sl.ep)) (0, 0, 0) =
      (sumQ ((ls.take k).map LowSlabW.w6),
       sumQ ((ls.take k).map LowSlabW.w8),
       sumQ ((ls.take k).map LowSlabW.ep)) := by
    intro k hk
    induction k with
    | zero => simp [sumQ_nil]
    | succ k ih =>
      have hklt : k < ls.length := hk
      have htake : ls.take (k + 1) = ls.take k ++ [ls[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt]
        rfl
      have hget : ls[k]! = ls[k] := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk), hget, htake, List.map_append, List.map_cons, List.map_nil]
      have hsum_append : ∀ (xs : List ℚ) (y : ℚ), sumQ (xs ++ [y]) = sumQ xs + y := by
        intro xs y
        unfold sumQ
        simp [List.foldl_append]
      rw [hsum_append, hsum_append, hsum_append]
  simpa using aux ls.length le_rfl

def normNOf (N : ℚ) (U : Option ℚ) : ℚ :=
  match U with | none => 1 | some _ => N

def errDenOf (N sqrtN : ℚ) (U : Option ℚ) : ℚ :=
  match U with | none => sqrtN | some _ => N

theorem marginFromRows_gt_of_witness (rs : List Row) (N : ℚ) (U : Option ℚ) (w : CellWitness)
    (hprep : checkPrep rs N U w = true)
    (hdom : checkDom rs N U w = true)
    (hdamps : checkDamps rs N w = true)
    (hlow : checkLow rs N w = true)
    (hmid : checkMid rs N w = true)
    (href : checkRef rs N w = true)
    (hfin : checkFinal N U w = true) :
    (9 / 500 : ℚ) < marginFromRows rs N U := by
  -- Extract checkPrep equalities and inequalities
  unfold checkPrep at hprep
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hprep
  rcases hprep with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvl_eq, hvu_eq⟩, hamin_eq⟩, hB3_eq⟩, hB4_eq⟩, hD_eq⟩,
      hsmin_eq⟩, hsmax_eq⟩, hsqrtN_eq⟩, hvl_gt1⟩, hvu_lt⟩, hamin_ge⟩,
      hN_pos⟩, hB3_nn⟩, hB4_nn⟩, hsqrtN_pos⟩, hrows_nn⟩
  have hvl_pos : 0 < w.vl := by linarith only [hvl_gt1]
  -- Extract checkDom
  unfold checkDom at hdom
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdom
  rcases hdom with ⟨⟨⟨⟨hc1_lo, hc1_hi⟩, hd1_eq⟩, hok2⟩, hAp_nn⟩
  have hdom1 := domMin_le rs N U w.c1 hc1_lo hc1_hi
  rw [hd1_eq] at hdom1
  have hA_le : (domMin rs N U).1 ≤ witnessA w := by
    unfold witnessA
    cases hc2 : w.c2 with
    | none =>
      simp only [hc2, Bool.and_eq_true, Bool.not_eq_true'] at hok2
      rw [hok2.1.1]
      exact hdom1.1
    | some c =>
      simp only [hc2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok2
      have hdom2 := domMin_le rs N U c hok2.1.1 hok2.1.2
      rw [hok2.2] at hdom2
      cases w.use2A <;> simpa using (by first | exact hdom1.1 | exact hdom2.1)
  have hAn_le : (domMin rs N U).2.1 ≤ witnessAn w := by
    unfold witnessAn
    cases hc2 : w.c2 with
    | none =>
      simp only [hc2, Bool.and_eq_true, Bool.not_eq_true'] at hok2
      rw [hok2.1.2]
      exact hdom1.2.1
    | some c =>
      simp only [hc2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok2
      have hdom2 := domMin_le rs N U c hok2.1.1 hok2.1.2
      rw [hok2.2] at hdom2
      cases w.use2An <;> simpa using (by first | exact hdom1.2.1 | exact hdom2.2.1)
  have hAp_le : (domMin rs N U).2.2 ≤ witnessAp w := by
    unfold witnessAp
    cases hc2 : w.c2 with
    | none =>
      simp only [hc2, Bool.and_eq_true, Bool.not_eq_true'] at hok2
      rw [hok2.2]
      exact hdom1.2.2
    | some c =>
      simp only [hc2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok2
      have hdom2 := domMin_le rs N U c hok2.1.1 hok2.1.2
      rw [hok2.2] at hdom2
      cases w.use2Ap <;> simpa using (by first | exact hdom1.2.2 | exact hdom2.2.2)
  have hA_nn : 0 ≤ (domMin rs N U).1 := domMin_fst_nonneg rs N U hrows_nn
  -- Extract checkDamps
  unfold checkDamps at hdamps
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hdamps
  rcases hdamps with ⟨⟨⟨hdLow_eq, hdMid_eq⟩, hdLow_pos⟩, hdMid_pos⟩
  have hdLow_len : w.dLow.length = 8 := by rw [← hdLow_eq, List.length_map]; decide
  have hdMid_len : w.dMid.length = 28 := by rw [← hdMid_eq, List.length_map]; decide
  have hdLow_at : ∀ i < 9,
      damp (groups rs (some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8)))) N 2 w.vu =
        w.dLow.getD (min i 7) 0 := by
    intro i hi
    rw [low_bu_getD i hi, ← hdLow_eq]
    have hlt : min i 7 < lowBus.length := by
      have : lowBus.length = 8 := by decide
      omega
    exact (getD_map_eq (fun bu => damp (groups rs (some bu)) N 2 w.vu) lowBus (min i 7) hlt 0 0).symm
  have hd_gb_eq : damp (groups rs (some (9 / 32 : ℚ))) N 2 w.vu = w.dLow.getD 7 0 := by
    have h := hdLow_at 7 (by omega)
    simpa [show min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((7 + 1 : ℕ) : ℚ) / 8) = 9 / 32 by decide +kernel] using h
  have hd_gb_pos : 0 < damp (groups rs (some (9 / 32 : ℚ))) N 2 w.vu := by
    rw [hd_gb_eq]
    have hmem : w.dLow.getD 7 0 ∈ w.dLow := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 7 < w.dLow.length),
        Option.getD_some]
      exact List.getElem_mem (by omega)
    exact hdLow_pos _ hmem
  have hguard_low : (List.range 9).all (fun i =>
      decide (0 < damp (groups rs (some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8)))) N 2 w.vu)) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [decide_eq_true_eq, hdLow_at i (List.mem_range.mp hi)]
    have hlt : min i 7 < w.dLow.length := by omega
    have hmem : w.dLow.getD (min i 7) 0 ∈ w.dLow := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact hdLow_pos _ hmem
  have hdMid_at : ∀ k < 28,
      damp (groups rs (some (midBus.getD k 0))) N 0 w.vu = w.dMid.getD k 0 := by
    intro k hk
    rw [← hdMid_eq]
    have hlt : k < midBus.length := by
      have : midBus.length = 28 := by decide
      omega
    exact (getD_map_eq (fun bu => damp (groups rs (some bu)) N 0 w.vu) midBus k hlt 0 0).symm
  have hdMid_2 : damp (groups rs (some (2 : ℚ))) N 0 w.vu = w.dMid.getD 27 0 := by
    rw [← mid_bu_last]
    exact hdMid_at 27 (by omega)
  have hguard_mid : ((9 / 32 : ℚ) :: midBus).all (fun s =>
      decide (0 < damp (groups rs (some (if s = 9 / 32 then 5 / 16 else min 2 (s + 1 / 16)))) N 0 w.vu)) = true := by
    rw [List.all_eq_true]
    intro s hs
    rw [decide_eq_true_eq]
    have hbu_mem : (if s = (9 / 32 : ℚ) then (5 / 16 : ℚ) else min 2 (s + 1 / 16)) ∈ midBus ++ [2] := by
      rw [← mid_guard_bus_eq]
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
    rcases List.mem_append.mp hbu_mem with hbm | hbe
    · have hmem : damp (groups rs (some (if s = 9 / 32 then 5 / 16 else min 2 (s + 1 / 16)))) N 0 w.vu ∈ w.dMid := by
        rw [← hdMid_eq]
        exact List.mem_map.mpr ⟨_, hbm, rfl⟩
      exact hdMid_pos _ hmem
    · simp only [List.mem_singleton] at hbe
      rw [hbe, hdMid_2]
      have hmem : w.dMid.getD 27 0 ∈ w.dMid := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 27 < w.dMid.length),
          Option.getD_some]
        exact List.getElem_mem (by omega)
      exact hdMid_pos _ hmem
  -- Extract checkFinal
  unfold checkFinal at hfin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
  rcases hfin with ⟨hbase'_pos, hmargin_gt⟩
  -- Rewrite marginFromRows via ReplayPrep to avoid duplicating prep expressions
  rw [marginFromRows_eq_prep]
  have hprep_eq : replayPrep rs N U =
      ⟨w.vl, w.vu, w.amin, w.B3, w.B4, w.D,
        (domMin rs N U).1, (domMin rs N U).2.1, (domMin rs N U).2.2⟩ := by
    unfold replayPrep domMin
    dsimp only
    cases U with
    | none =>
      dsimp only at hamin_eq hD_eq ⊢
      rw [hvl_eq, hB3_eq, hB4_eq, hD_eq, hamin_eq, hvu_eq]
    | some u =>
      dsimp only at hamin_eq hD_eq ⊢
      rw [hvl_eq, hB3_eq, hB4_eq, hD_eq, hamin_eq, hvu_eq]
  rw [hprep_eq]
  unfold marginFromPrep
  dsimp only
  rw [hsmin_eq, hsmax_eq, hsqrtN_eq, mid_slabs_eq]
  -- Compare base and G
  have hnormN_pos : 0 < normNOf N U := by
    unfold normNOf
    cases U with
    | none => norm_num
    | some _ => exact hN_pos
  have hA2_le : (domMin rs N U).1 * (domMin rs N U).1 ≤ witnessA w * witnessA w :=
    mul_le_mul hA_le hA_le hA_nn (hA_nn.trans hA_le)
  have hbase_le :
      1 - (3 / 2) * w.D / (w.vl * normNOf N U) - (13 / 5) * witnessA w * witnessA w / (w.vl * normNOf N U) ≤
      1 - (3 / 2) * w.D / (w.vl * normNOf N U) - (13 / 5) * (domMin rs N U).1 * (domMin rs N U).1 / (w.vl * normNOf N U) := by
    have hden_pos : 0 < w.vl * normNOf N U := mul_pos hvl_pos hnormN_pos
    have hdiv : (13 / 5) * (domMin rs N U).1 * (domMin rs N U).1 / (w.vl * normNOf N U) ≤
        (13 / 5) * witnessA w * witnessA w / (w.vl * normNOf N U) := by
      apply div_le_div_of_nonneg_right _ hden_pos.le
      nlinarith only [hA2_le]
    linarith only [hdiv]
  have hbase_pos : 0 < 1 - (3 / 2) * w.D / (w.vl * normNOf N U) -
      (13 / 5) * (domMin rs N U).1 * (domMin rs N U).1 / (w.vl * normNOf N U) :=
    lt_of_lt_of_le hbase'_pos hbase_le
  have hG_le :
      down ((1253 / 1000) *
        (1 - (3 / 2) * w.D / (w.vl * normNOf N U) - (13 / 5) * witnessA w * witnessA w / (w.vl * normNOf N U))) ≤
      down ((1253 / 1000) *
        (1 - (3 / 2) * w.D / (w.vl * normNOf N U) - (13 / 5) * (domMin rs N U).1 * (domMin rs N U).1 / (w.vl * normNOf N U))) :=
    down_mono (mul_le_mul_of_nonneg_left hbase_le (by norm_num))
  -- Resolve the if-guard
  have hguard : 1 < w.vl ∧ w.vu < 25 / 16 ∧ 16 / 25 ≤ w.amin ∧
      0 < 1 - (3 / 2) * w.D / (w.vl * normNOf N U) -
          (13 / 5) * (domMin rs N U).1 * (domMin rs N U).1 / (w.vl * normNOf N U) ∧
      0 < damp (groups rs (some (9 / 32 : ℚ))) N 2 w.vu ∧
      (List.range 9).all (fun i => decide (0 < damp
        (groups rs (some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8)))) N 2 w.vu)) = true ∧
      ((9 / 32 : ℚ) :: midBus).all (fun s => decide (0 < damp (groups rs
        (some (if s = 9 / 32 then 5 / 16 else min 2 (s + 1 / 16)))) N 0 w.vu)) = true :=
    ⟨hvl_gt1, hvu_lt, hamin_ge, hbase_pos, hd_gb_pos, hguard_low, hguard_mid⟩
  split_ifs with hcond
  swap
  · exact False.elim (hcond hguard)
  -- Bound low-arc errors (e6, e8, ep)
  have hlow_bounds :
      let B : ℚ := 9 / 32
      let p := domMin rs N U
      let low9 := (List.range 9).foldl (fun (e6, e8, ep) i =>
        let al := B * (i : ℚ) / 8
        let bu := min B (B * ((i + 1 : ℕ) : ℚ) / 8)
        let gs := groups rs (some bu)
        let d := damp gs N 2 w.vu
        let aa := al * w.smin
        let bb := if i < 8 then some (bu * w.smin) else w.smax.map (B * ·)
        let cc := moment d aa bb 6
        let w6 := reward gs N aa bb d 6 w.vu 1
        let w8 := reward gs N aa bb d 8 w.vu 1
        let w26 := reward gs N aa bb d 6 w.vu 2
        (e6 + w6, e8 + w8, ep + up (min (p.2.1 * cc) (p.2.2 * sqrtUp (cc * w26))))) (0, 0, 0)
      let gb := groups rs (some B)
      let d := damp gb N 2 w.vu
      let bb := w.smax.map (B * ·)
      min low9.1 (reward gb N 0 bb d 6 w.vu 1) ≤ w.e6 ∧
      min low9.2.1 (reward gb N 0 bb d 8 w.vu 1) ≤ w.e8 ∧
      min low9.2.2 (up (p.2.1 * moment d 0 bb 6)) ≤ w.ep := by
    dsimp only
    unfold checkLow at hlow
    dsimp only at hlow
    cases hwhole : w.useWhole with
    | true =>
      simp only [hwhole, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlow
      rcases hlow with ⟨⟨⟨⟨hJ6_nn, hJ6_eq⟩, he6_eq⟩, he8_eq⟩, hep_eq⟩
      rw [hd_gb_eq]
      refine ⟨?_, ?_, ?_⟩
      · exact (min_le_right _ _).trans ((reward_le_pickRow rs (some (9 / 32)) N 0
          (w.smax.map ((9 / 32 : ℚ) * ·)) (w.dLow.getD 7 0) 6 w.vu 1 w.wholeJ6 hJ6_eq w.wholeIdx6).trans_eq he6_eq)
      · exact (min_le_right _ _).trans ((reward_le_pickRow rs (some (9 / 32)) N 0
          (w.smax.map ((9 / 32 : ℚ) * ·)) (w.dLow.getD 7 0) 8 w.vu 1 _ rfl w.wholeIdx8).trans_eq he8_eq)
      · refine (min_le_right _ _).trans ?_
        rw [hJ6_eq, ← hep_eq]
        exact up_mono (mul_le_mul_of_nonneg_right hAn_le hJ6_nn)
    | false =>
      simp only [hwhole, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true] at hlow
      rcases hlow with ⟨⟨⟨⟨hlen, hls_all⟩, he6_eq⟩, he8_eq⟩, hep_eq⟩
      have hstep := low_fold_step_le
        (fun i =>
          let B : ℚ := 9 / 32
          let al := B * (i : ℚ) / 8
          let bu := min B (B * ((i + 1 : ℕ) : ℚ) / 8)
          let gs := groups rs (some bu)
          let d := damp gs N 2 w.vu
          let aa := al * w.smin
          let bb := if i < 8 then some (bu * w.smin) else w.smax.map (B * ·)
          let cc := moment d aa bb 6
          let w6 := reward gs N aa bb d 6 w.vu 1
          let w8 := reward gs N aa bb d 8 w.vu 1
          let w26 := reward gs N aa bb d 6 w.vu 2
          (w6, w8, up (min ((domMin rs N U).2.1 * cc) ((domMin rs N U).2.2 * sqrtUp (cc * w26)))))
        (fun i =>
          let sl := w.lowSlabs[i]!
          (sl.w6, sl.w8, sl.ep))
        9
        (fun i hi => by
          have hitem := hls_all i (List.mem_range.mpr hi)
          have hilt : i < w.lowSlabs.length := by omega
          have hget : w.lowSlabs[i]? = some w.lowSlabs[i] := List.getElem?_eq_getElem hilt
          have hget! : w.lowSlabs[i]! = w.lowSlabs[i] := by
            simp [List.getElem!_eq_getElem?_getD, hget]
          rw [hget] at hitem
          dsimp only at hitem ⊢
          rw [hget!]
          set sl := w.lowSlabs[i]
          unfold checkLowSlab at hitem
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hitem
          rcases hitem with ⟨⟨⟨⟨hcc_nn, hcc_eq⟩, hw6_eq⟩, hw8_eq⟩, hep_sl⟩
          rw [hdLow_at i hi]
          refine ⟨?_, ?_, ?_⟩
          · exact (reward_le_pickRow rs _ N _ _ _ 6 w.vu 1 sl.cc hcc_eq sl.idx6).trans_eq hw6_eq
          · exact (reward_le_pickRow rs _ N _ _ _ 8 w.vu 1 _ rfl sl.idx8).trans_eq hw8_eq
          · rw [hcc_eq]
            cases huse : sl.useAp with
            | false =>
              simp only [huse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hep_sl
              rw [← hep_sl]
              exact up_mono ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hAn_le hcc_nn))
            | true =>
              simp only [huse, ↓reduceIte, beq_iff_eq] at hep_sl
              rw [← hep_sl]
              apply up_mono
              apply (min_le_right _ _).trans
              have hw26_le := reward_le_pickRow rs
                (some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8)))
                N ((9 / 32 : ℚ) * (i : ℚ) / 8 * w.smin)
                (if i < 8 then some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8) * w.smin)
                 else w.smax.map ((9 / 32 : ℚ) * ·))
                (w.dLow.getD (min i 7) 0) 6 w.vu 2 sl.cc hcc_eq sl.idx26
              have hsq_le : sqrtUp (sl.cc * reward
                  (groups rs (some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8))))
                  N ((9 / 32 : ℚ) * (i : ℚ) / 8 * w.smin)
                  (if i < 8 then some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8) * w.smin)
                   else w.smax.map ((9 / 32 : ℚ) * ·))
                  (w.dLow.getD (min i 7) 0) 6 w.vu 2) ≤
                sqrtUp (sl.cc * rewardPickRow rs
                  (some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8)))
                  N ((9 / 32 : ℚ) * (i : ℚ) / 8 * w.smin)
                  (if i < 8 then some (min (9 / 32 : ℚ) ((9 / 32 : ℚ) * ((i + 1 : ℕ) : ℚ) / 8) * w.smin)
                   else w.smax.map ((9 / 32 : ℚ) * ·))
                  (w.dLow.getD (min i 7) 0) 6 w.vu 2 sl.cc sl.idx26) :=
                sqrtUp_mono (mul_le_mul_of_nonneg_left hw26_le hcc_nn)
              exact mul_le_mul hAp_le hsq_le (sqrtUp_nonneg _) hAp_nn)
      have hfold_eq : (List.range 9).foldl
          (fun (a, b, c) i =>
            let sl := w.lowSlabs[i]!
            (a + sl.w6, b + sl.w8, c + sl.ep)) (0, 0, 0) = (w.e6, w.e8, w.ep) := by
        rw [← hlen, low_fold_sumQ, he6_eq, he8_eq, hep_eq]
      dsimp only at hstep
      rw [hfold_eq] at hstep
      exact ⟨(min_le_left _ _).trans hstep.1,
             (min_le_left _ _).trans hstep.2.1,
             (min_le_left _ _).trans hstep.2.2⟩
  -- Bound err
  have herr_le :
      let B : ℚ := 9 / 32
      let p := domMin rs N U
      let low9 := (List.range 9).foldl (fun (e6, e8, ep) i =>
        let al := B * (i : ℚ) / 8
        let bu := min B (B * ((i + 1 : ℕ) : ℚ) / 8)
        let gs := groups rs (some bu)
        let d := damp gs N 2 w.vu
        let aa := al * w.smin
        let bb := if i < 8 then some (bu * w.smin) else w.smax.map (B * ·)
        let cc := moment d aa bb 6
        let w6 := reward gs N aa bb d 6 w.vu 1
        let w8 := reward gs N aa bb d 8 w.vu 1
        let w26 := reward gs N aa bb d 6 w.vu 2
        (e6 + w6, e8 + w8, ep + up (min (p.2.1 * cc) (p.2.2 * sqrtUp (cc * w26))))) (0, 0, 0)
      let gb := groups rs (some B)
      let d := damp gb N 2 w.vu
      let bb := w.smax.map (B * ·)
      let e6 := min low9.1 (reward gb N 0 bb d 6 w.vu 1)
      let e8 := min low9.2.1 (reward gb N 0 bb d 8 w.vu 1)
      let ep := min low9.2.2 (up (p.2.1 * moment d 0 bb 6))
      up (w.B4 * e6 / (24 * w.vl * w.vl * N) +
        w.B3 * w.B3 * e8 / (72 * w.vl ^ 3 * N) +
        w.B3 * ep / (6 * w.vl * w.vl * errDenOf N w.sqrtN U)) ≤
      up (w.B4 * w.e6 / (24 * w.vl * w.vl * N) +
        w.B3 * w.B3 * w.e8 / (72 * w.vl ^ 3 * N) +
        w.B3 * w.ep / (6 * w.vl * w.vl * errDenOf N w.sqrtN U)) := by
    dsimp only
    apply up_mono
    have hden1 : 0 < 24 * w.vl * w.vl * N := by positivity
    have hden2 : 0 < 72 * w.vl ^ 3 * N := by positivity
    have hden3_fac : 0 < errDenOf N w.sqrtN U := by
      unfold errDenOf
      cases U with
      | none => exact hsqrtN_pos
      | some _ => exact hN_pos
    have hden3 : 0 < 6 * w.vl * w.vl * errDenOf N w.sqrtN U :=
      mul_pos (mul_pos (mul_pos (by norm_num) hvl_pos) hvl_pos) hden3_fac
    have ht1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlow_bounds.1 hB4_nn) hden1.le
    have ht2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlow_bounds.2.1 (mul_nonneg hB3_nn hB3_nn)) hden2.le
    have ht3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlow_bounds.2.2 hB3_nn) hden3.le
    exact add_le_add (add_le_add ht1 ht2) ht3
  -- Bound t2
  have ht2_le :
      sumQ ((((9 / 32 : ℚ) :: midBus).zip (((9 / 32 : ℚ) :: midBus).drop 1 ++ [2])).map
        (fun (al, bu) =>
          let gs := groups rs (some bu)
          let dd := damp gs N 0 w.vu
          let aa := al * w.smin
          let bb := if al < 2 then some (bu * w.smin) else w.smax.map (2 * ·)
          reward gs N aa bb dd 2 w.vu 1)) +
        tailExp2 (w.sqrtN / 25) (2 * w.smin) + 2 * tailExp2 (w.sqrtN / 80) (8 * w.smin) ≤ w.t2 := by
    unfold checkMid at hmid
    simp only [beq_iff_eq] at hmid
    rw [← hmid]
    have hsum_le : sumQ ((((9 / 32 : ℚ) :: midBus).zip (((9 / 32 : ℚ) :: midBus).drop 1 ++ [2])).map
        (fun (al, bu) =>
          let gs := groups rs (some bu)
          let dd := damp gs N 0 w.vu
          let aa := al * w.smin
          let bb := if al < 2 then some (bu * w.smin) else w.smax.map (2 * ·)
          reward gs N aa bb dd 2 w.vu 1)) ≤
        sumQ ((midTriples w).map (fun ((al, bu), (dd, pk)) => midTermPick rs N w al bu dd pk)) := by
      apply sumQ_le_of_forall₂
      rw [mid_zip_eq, List.forall₂_iff_get]
      have hlen_pairs : (((9 / 32 : ℚ) :: midBus).zip (midBus ++ [2])).length = 29 := by decide
      have hlen_damps : (w.dMid ++ [w.dMid.getD 27 0]).length = 29 := by simp [hdMid_len]
      have hlen_picks : ((List.range 29).map (fun k => w.midPicks.getD k none)).length = 29 := by simp
      have hlen_triples : (midTriples w).length = 29 := by
        unfold midTriples
        rw [List.length_zip, hlen_pairs, List.length_zip, hlen_damps, hlen_picks]
        rfl
      refine ⟨by simp [hlen_pairs, hlen_triples], ?_⟩
      intro i hi1 hi2
      simp only [List.get_eq_getElem, List.getElem_map]
      have hi29 : i < 29 := by simpa [hlen_pairs] using hi1
      have hmb_len : midBus.length = 28 := by decide
      have hmb2_len : (midBus ++ [2]).length = 29 := by decide
      have htri : (midTriples w)[i] =
          ((((9 / 32 : ℚ) :: midBus).zip (midBus ++ [2]))[i]'(by omega),
           ((w.dMid ++ [w.dMid.getD 27 0])[i]'(by omega),
            w.midPicks.getD i none)) := by
        unfold midTriples
        simp [List.getElem_zip]
      rw [htri]
      set pr := (((9 / 32 : ℚ) :: midBus).zip (midBus ++ [2]))[i]'(by omega)
      have hbu_eq : pr.2 = (midBus ++ [2])[i]'(by omega) := by
        simp [pr, List.getElem_zip]
      have hdd_eq : damp (groups rs (some pr.2)) N 0 w.vu = (w.dMid ++ [w.dMid.getD 27 0])[i]'(by omega) := by
        rw [hbu_eq]
        by_cases hi28 : i < 28
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          have hget : midBus[i]'(by omega) = midBus.getD i 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < midBus.length)]
          have hgetd : w.dMid[i]'(by omega) = w.dMid.getD i 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < w.dMid.length)]
          rw [hget, hgetd]
          exact hdMid_at i hi28
        · have hi_eq : i = 28 := by omega
          subst hi_eq
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp [hdMid_len, hmb_len, hdMid_2]
      dsimp only [midTermPick]
      rw [hdd_eq]
      exact reward_le_pickRow rs (some pr.2) N (pr.1 * w.smin)
        (if pr.1 < 2 then some (pr.2 * w.smin) else w.smax.map (2 * ·))
        ((w.dMid ++ [w.dMid.getD 27 0])[i]'(by omega)) 2 w.vu 1 _ rfl (w.midPicks.getD i none)
    linarith only [hsum_le]
  -- Bound ref
  have href_le :
      up (reward (groups rs none) N ((9 / 32 : ℚ) * w.smin) none (w.amin / 2) 2 w.vu 1 +
        reward (groups rs none) N 0 none (w.amin / 2) 4 w.vu 1 / (768 * N * w.vl)) ≤ w.ref := by
    unfold checkRef at href
    simp only [beq_iff_eq] at href
    rw [← href]
    apply up_mono
    have hr2 := reward_le_pickRow rs none N ((9 / 32 : ℚ) * w.smin) none (w.amin / 2) 2 w.vu 1 _ rfl w.idxRef2
    have hr4 := reward_le_pickRow rs none N 0 none (w.amin / 2) 4 w.vu 1 _ rfl w.idxRef4
    have hden : 0 < 768 * N * w.vl := by positivity
    exact add_le_add hr2 (div_le_div_of_nonneg_right hr4 hden.le)
  -- Final combination
  unfold normNOf at hG_le
  unfold errDenOf at herr_le
  exact lt_of_lt_of_le hmargin_gt
    (down_mono (sub_le_sub (sub_le_sub (sub_le_sub hG_le herr_le) ht2_le) href_le))

theorem adaptive_accepted_fast (b i : ℕ) (rs : List Row) (w : CellWitness)
    (hrows : (List.range 19).map
      (row ((adaptiveLeft b i : ℚ) / 256) ((adaptiveRight b i : ℚ) / 256)) = rs)
    (hprep : checkPrep rs (band b).1 (band b).2 w = true)
    (hdom : checkDom rs (band b).1 (band b).2 w = true)
    (hdamps : checkDamps rs (band b).1 w = true)
    (hlow : checkLow rs (band b).1 w = true)
    (hmid : checkMid rs (band b).1 w = true)
    (href : checkRef rs (band b).1 w = true)
    (hfin : checkFinal (band b).1 (band b).2 w = true) :
    adaptiveAccepted b i = true := by
  unfold adaptiveAccepted
  rw [decide_eq_true_eq, margin_eq_fromRows, hrows]
  exact marginFromRows_gt_of_witness rs (band b).1 (band b).2 w
    hprep hdom hdamps hlow hmid href hfin

#print axioms marginFromRows_gt_of_witness
#print axioms adaptive_accepted_fast

end Swarm.BBFM7.DirectedScalarReplay
