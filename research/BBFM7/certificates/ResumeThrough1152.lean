import BBFM7ResumeFill1024To1024Result
import BBFM7ResumeFill1025To1151Result
import BBFM7Resume1152To1152Result

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume

theorem source1024To1152 (m k : ℕ) (hlo : 1024 ≤ m) (hhi : m ≤ 1152)
    (hk : 1 ≤ k) (hcut : k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hfirst : m = 1024
  · exact p1024To1024FillSource m k hlo hfirst.le hk hcut
  by_cases hrest : m ≤ 1151
  · exact p1025To1151FillSource m k (by omega) hrest hk hcut
  have hlast : m = 1152 := by omega
  subst m
  exact sourceAt1152 k hk hcut

#print axioms source1024To1152
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
