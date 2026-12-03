import Swarm.Contributions.BBFM7LazyCarryCutRange755
import Pilot756_763
import Pilot764_771
import Pilot772_779
import Pilot780_787
import Pilot788_795
import Pilot796_803
import Pilot804_811
import Pilot812_819
import Pilot820_827
import Pilot828_835
import Pilot836_843
import Pilot844_851
import Pilot852_859
import Pilot860_867
import Pilot868_875
import Pilot876_883
import Pilot884_891
import Pilot892_899
import Pilot900_907
import Pilot908_915

namespace Swarm.BBFM7.LazyCarry.BitReplay
theorem sourceThrough915 (m k : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 915)
    (hk : 1 ≤ k) (hregion : m < 512 ∨ k < finiteCut m) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases h755 : m ≤ 755
  · exact source_finite_cut_through755 m k hm h755 hk hregion
  have hcut := hregion.resolve_left (by omega)
  by_cases h763 : m ≤ 763
  · exact Pilot756_763_source m k (by omega) h763 hk hcut
  by_cases h771 : m ≤ 771
  · exact Pilot764_771_source m k (by omega) h771 hk hcut
  by_cases h779 : m ≤ 779
  · exact Pilot772_779_source m k (by omega) h779 hk hcut
  by_cases h787 : m ≤ 787
  · exact Pilot780_787_source m k (by omega) h787 hk hcut
  by_cases h795 : m ≤ 795
  · exact Pilot788_795_source m k (by omega) h795 hk hcut
  by_cases h803 : m ≤ 803
  · exact Pilot796_803_source m k (by omega) h803 hk hcut
  by_cases h811 : m ≤ 811
  · exact Pilot804_811_source m k (by omega) h811 hk hcut
  by_cases h819 : m ≤ 819
  · exact Pilot812_819_source m k (by omega) h819 hk hcut
  by_cases h827 : m ≤ 827
  · exact Pilot820_827_source m k (by omega) h827 hk hcut
  by_cases h835 : m ≤ 835
  · exact Pilot828_835_source m k (by omega) h835 hk hcut
  by_cases h843 : m ≤ 843
  · exact Pilot836_843_source m k (by omega) h843 hk hcut
  by_cases h851 : m ≤ 851
  · exact Pilot844_851_source m k (by omega) h851 hk hcut
  by_cases h859 : m ≤ 859
  · exact Pilot852_859_source m k (by omega) h859 hk hcut
  by_cases h867 : m ≤ 867
  · exact Pilot860_867_source m k (by omega) h867 hk hcut
  by_cases h875 : m ≤ 875
  · exact Pilot868_875_source m k (by omega) h875 hk hcut
  by_cases h883 : m ≤ 883
  · exact Pilot876_883_source m k (by omega) h883 hk hcut
  by_cases h891 : m ≤ 891
  · exact Pilot884_891_source m k (by omega) h891 hk hcut
  by_cases h899 : m ≤ 899
  · exact Pilot892_899_source m k (by omega) h899 hk hcut
  by_cases h907 : m ≤ 907
  · exact Pilot900_907_source m k (by omega) h907 hk hcut
  exact Pilot908_915_source m k (by omega) hhi hk hcut
#print axioms sourceThrough915
end Swarm.BBFM7.LazyCarry.BitReplay
