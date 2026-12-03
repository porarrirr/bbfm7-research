import Swarm.Contributions.BBFM7LazyCarryBitRange272
import Swarm.Contributions.BBFM7LazyCarryBitWindows.M511

namespace Swarm.BBFM7.LazyCarry.BitReplay

/-- The source inequality through the odd successor of even row `2 * 511`. -/
theorem source_through1023 (n k : ℕ) (hn : 6 ≤ n) (hhi : n ≤ 1023) (hk : 1 ≤ k) :
    (numB n).coeff (k-1) * (numB n).coeff (k+1) ≤ ((numB n).coeff k)^2 := by
  by_cases h272 : n ≤ 545
  · exact source_through545 n k hn h272 hk
  by_cases h288 : n ≤ 577
  · exact source_interval_of_window (by decide) window288 n k hn (by omega) h288 hk
  by_cases h304 : n ≤ 609
  · exact source_interval_of_window (by decide) window304 n k hn (by omega) h304 hk
  by_cases h320 : n ≤ 641
  · exact source_interval_of_window (by decide) window320 n k hn (by omega) h320 hk
  by_cases h336 : n ≤ 673
  · exact source_interval_of_window (by decide) window336 n k hn (by omega) h336 hk
  by_cases h352 : n ≤ 705
  · exact source_interval_of_window (by decide) window352 n k hn (by omega) h352 hk
  by_cases h368 : n ≤ 737
  · exact source_interval_of_window (by decide) window368 n k hn (by omega) h368 hk
  by_cases h384 : n ≤ 769
  · exact source_interval_of_window (by decide) window384 n k hn (by omega) h384 hk
  by_cases h392 : n ≤ 785
  · exact source_interval_of_window (by decide) window392 n k hn (by omega) h392 hk
  by_cases h400 : n ≤ 801
  · exact source_interval_of_window (by decide) window400 n k hn (by omega) h400 hk
  by_cases h408 : n ≤ 817
  · exact source_interval_of_window (by decide) window408 n k hn (by omega) h408 hk
  by_cases h416 : n ≤ 833
  · exact source_interval_of_window (by decide) window416 n k hn (by omega) h416 hk
  by_cases h424 : n ≤ 849
  · exact source_interval_of_window (by decide) window424 n k hn (by omega) h424 hk
  by_cases h432 : n ≤ 865
  · exact source_interval_of_window (by decide) window432 n k hn (by omega) h432 hk
  by_cases h440 : n ≤ 881
  · exact source_interval_of_window (by decide) window440 n k hn (by omega) h440 hk
  by_cases h448 : n ≤ 897
  · exact source_interval_of_window (by decide) window448 n k hn (by omega) h448 hk
  by_cases h456 : n ≤ 913
  · exact source_interval_of_window (by decide) window456 n k hn (by omega) h456 hk
  by_cases h464 : n ≤ 929
  · exact source_interval_of_window (by decide) window464 n k hn (by omega) h464 hk
  by_cases h472 : n ≤ 945
  · exact source_interval_of_window (by decide) window472 n k hn (by omega) h472 hk
  by_cases h480 : n ≤ 961
  · exact source_interval_of_window (by decide) window480 n k hn (by omega) h480 hk
  by_cases h488 : n ≤ 977
  · exact source_interval_of_window (by decide) window488 n k hn (by omega) h488 hk
  by_cases h496 : n ≤ 993
  · exact source_interval_of_window (by decide) window496 n k hn (by omega) h496 hk
  by_cases h504 : n ≤ 1009
  · exact source_interval_of_window (by decide) window504 n k hn (by omega) h504 hk
  exact source_interval_of_window (by decide) window511 n k hn (by omega) hhi hk

end Swarm.BBFM7.LazyCarry.BitReplay

#print axioms Swarm.BBFM7.LazyCarry.BitReplay.source_through1023
