import Swarm.Contributions.BBFM7DirectedScalarReplay

/-! Exact proof-level staging: the scalar evaluator is unchanged.  The
pivot rows depend on the pivot interval, not on the count band.  A
closed equality for each row list is checked once and shared by all
four bands.  Every remaining margin comparison is still checked by
the kernel using the original arithmetic. -/

namespace Swarm.BBFM7.DirectedScalarReplay

theorem margin_eq_fromRows (a b N : ℚ) (U : Option ℚ) :
    margin a b N U = marginFromRows ((List.range 19).map (row a b)) N U := rfl

deriving instance DecidableEq for Row

theorem cellAccepted_from_rows (b i : ℕ) (rs : List Row)
    (hrows : (List.range 19).map
      (row ((128+(i:ℚ))/256) ((129+(i:ℚ))/256)) = rs)
    (h : decide ((9/500:ℚ) < marginFromRows rs (band b).1 (band b).2) = true) :
    cellAccepted b i = true := by
  have hm : cellMargin b i =
      margin ((128+(i:ℚ))/256) ((129+(i:ℚ))/256) (band b).1 (band b).2 := by
    unfold cellMargin
    cases band b
    rfl
  unfold cellAccepted
  rw [hm, margin_eq_fromRows, hrows]
  exact h

end Swarm.BBFM7.DirectedScalarReplay
