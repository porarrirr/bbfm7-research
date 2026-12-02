import Swarm.Contributions.BBFM7LazyCarryBitRange511
import Swarm.Contributions.BBFM7LazyCarryCutWindows.M755

namespace Swarm.BBFM7.LazyCarry.BitReplay

open Swarm.BBFM7Structural (CoefficientLC)

/-- Full rows below 512 and the strict finite cutoff for the later rows. -/
theorem source_finite_cut_through755 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 755)
    (hk : 1 ≤ k) (hregion : m < 512 ∨ k < finiteCut m) :
    CoefficientLC (numB (2*m)) k := by
  by_cases hsmall : m < 512
  · exact source_through1023 (2*m) k (by omega) (by omega) hk
  have hcut := hregion.resolve_left hsmall
  by_cases h527 : m ≤ 527
  · exact rangeBelow_sound (by decide) cutWindow527 m k (by omega) h527 hk hcut
  by_cases h559 : m ≤ 559
  · exact rangeBelow_sound (by decide) cutWindow559 m k (by omega) h559 hk hcut
  by_cases h591 : m ≤ 591
  · exact rangeBelow_sound (by decide) cutWindow591 m k (by omega) h591 hk hcut
  by_cases h623 : m ≤ 623
  · exact rangeBelow_sound (by decide) cutWindow623 m k (by omega) h623 hk hcut
  by_cases h655 : m ≤ 655
  · exact rangeBelow_sound (by decide) cutWindow655 m k (by omega) h655 hk hcut
  by_cases h671 : m ≤ 671
  · exact rangeBelow_sound (by decide) cutWindow671 m k (by omega) h671 hk hcut
  by_cases h687 : m ≤ 687
  · exact rangeBelow_sound (by decide) cutWindow687 m k (by omega) h687 hk hcut
  by_cases h703 : m ≤ 703
  · exact rangeBelow_sound (by decide) cutWindow703 m k (by omega) h703 hk hcut
  by_cases h719 : m ≤ 719
  · exact rangeBelow_sound (by decide) cutWindow719 m k (by omega) h719 hk hcut
  by_cases h727 : m ≤ 727
  · exact rangeBelow_sound (by decide) cutWindow727 m k (by omega) h727 hk hcut
  by_cases h735 : m ≤ 735
  · exact rangeBelow_sound (by decide) cutWindow735 m k (by omega) h735 hk hcut
  by_cases h739 : m ≤ 739
  · exact rangeBelow_sound (by decide) cutWindow739 m k (by omega) h739 hk hcut
  by_cases h743 : m ≤ 743
  · exact rangeBelow_sound (by decide) cutWindow743 m k (by omega) h743 hk hcut
  by_cases h747 : m ≤ 747
  · exact rangeBelow_sound (by decide) cutWindow747 m k (by omega) h747 hk hcut
  by_cases h751 : m ≤ 751
  · exact rangeBelow_sound (by decide) cutWindow751 m k (by omega) h751 hk hcut
  exact rangeBelow_sound (by decide) cutWindow755 m k (by omega) hhi hk hcut

end Swarm.BBFM7.LazyCarry.BitReplay

#print axioms Swarm.BBFM7.LazyCarry.BitReplay.source_finite_cut_through755
