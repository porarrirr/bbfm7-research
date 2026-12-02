import Swarm.Contributions.BBFM7BellmanSourceTailCore

namespace Swarm.BBFM7.BellmanSourceCountCore

structure QRow where
  s : ℚ
  v : ℚ
  c : ℚ
  b : ℚ

noncomputable def realRow (r : QRow) (N : ℝ) : RRow :=
  ⟨min (r.s:ℝ) (N*(r.c:ℝ))+(r.b:ℝ),
   min (r.v:ℝ) (N*(r.c:ℝ))+2*(r.b:ℝ), (r.b:ℝ)⟩
def strides : List ℕ := [1,2,4,8,16,32]
def capRow (Z : ℚ) (w : ℕ) : QRow :=
  let factor : ℚ := if w=1 then 32/31 else 1
  ⟨(w:ℚ)*factor*(1+Z^w),2*(w:ℚ)*factor*(1+Z^w),
    2*Z^(w-1),2*(w:ℚ)*Z^(2*w)⟩
def rows (Z : ℚ) : List QRow := strides.map (capRow Z)
def correctionCap (Z : ℚ) : ℚ :=
  ((rows Z).map QRow.b).sum+1/10^12

end Swarm.BBFM7.BellmanSourceCountCore
