import BBFM7Projected1729To1920Window1744
import BBFM7Projected1729To1920Window1760
import BBFM7Projected1729To1920Window1776
import BBFM7Projected1729To1920Window1792
import BBFM7Projected1729To1920Window1808
import BBFM7Projected1729To1920Window1824
import BBFM7Projected1729To1920Window1840
import BBFM7Projected1729To1920Window1856
import BBFM7Projected1729To1920Window1872
import BBFM7Projected1729To1920Window1888
import BBFM7Projected1729To1920Window1904
import BBFM7Projected1729To1920Window1920

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1729To1920ProjectedRep1728 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1728.Rep 8174 8312 1728 11 :=
  project_rep (by decide) h

theorem p1729To1920ProjectedRep1744 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1744.Rep 8174 8312 1744 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1728 h) (by decide) p1729To1920ProjectedEdge1744

theorem p1729To1920ProjectedRep1760 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1760.Rep 8174 8312 1760 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1744 h) (by decide) p1729To1920ProjectedEdge1760

theorem p1729To1920ProjectedRep1776 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1776.Rep 8174 8312 1776 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1760 h) (by decide) p1729To1920ProjectedEdge1776

theorem p1729To1920ProjectedRep1792 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1792.Rep 8174 8312 1792 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1776 h) (by decide) p1729To1920ProjectedEdge1792

theorem p1729To1920ProjectedRep1808 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1808.Rep 8174 8312 1808 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1792 h) (by decide) p1729To1920ProjectedEdge1808

theorem p1729To1920ProjectedRep1824 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1824.Rep 8174 8312 1824 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1808 h) (by decide) p1729To1920ProjectedEdge1824

theorem p1729To1920ProjectedRep1840 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1840.Rep 8174 8312 1840 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1824 h) (by decide) p1729To1920ProjectedEdge1840

theorem p1729To1920ProjectedRep1856 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1856.Rep 8174 8312 1856 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1840 h) (by decide) p1729To1920ProjectedEdge1856

theorem p1729To1920ProjectedRep1872 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1872.Rep 8174 8312 1872 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1856 h) (by decide) p1729To1920ProjectedEdge1872

theorem p1729To1920ProjectedRep1888 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1888.Rep 8174 8312 1888 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1872 h) (by decide) p1729To1920ProjectedEdge1888

theorem p1729To1920ProjectedRep1904 (h : p2047To2047State1728.Rep 8174 9014 1728 11) :
    p1729To1920ProjectedState1904.Rep 8174 8312 1904 11 :=
  checkpoint_rep (p1729To1920ProjectedRep1888 h) (by decide) p1729To1920ProjectedEdge1904

theorem source1729To1920Projected (h : p2047To2047State1728.Rep 8174 9014 1728 11)
    (m k : ℕ) (hlo : 1728 < m) (hhi : m ≤ 1920) (hk : 1 ≤ k)
    (hcut : k < finiteCut m) : Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hb : m ≤ 1744
  · exact block_sound (p1729To1920ProjectedRep1728 h) (by decide) p1729To1920ProjectedCert1744 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1760
  · exact block_sound (p1729To1920ProjectedRep1744 h) (by decide) p1729To1920ProjectedCert1760 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1776
  · exact block_sound (p1729To1920ProjectedRep1760 h) (by decide) p1729To1920ProjectedCert1776 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1792
  · exact block_sound (p1729To1920ProjectedRep1776 h) (by decide) p1729To1920ProjectedCert1792 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1808
  · exact block_sound (p1729To1920ProjectedRep1792 h) (by decide) p1729To1920ProjectedCert1808 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1824
  · exact block_sound (p1729To1920ProjectedRep1808 h) (by decide) p1729To1920ProjectedCert1824 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1840
  · exact block_sound (p1729To1920ProjectedRep1824 h) (by decide) p1729To1920ProjectedCert1840 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1856
  · exact block_sound (p1729To1920ProjectedRep1840 h) (by decide) p1729To1920ProjectedCert1856 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1872
  · exact block_sound (p1729To1920ProjectedRep1856 h) (by decide) p1729To1920ProjectedCert1872 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1888
  · exact block_sound (p1729To1920ProjectedRep1872 h) (by decide) p1729To1920ProjectedCert1888 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1904
  · exact block_sound (p1729To1920ProjectedRep1888 h) (by decide) p1729To1920ProjectedCert1904 m k (by omega) hb hk hcut
  exact block_sound (p1729To1920ProjectedRep1904 h) (by decide) p1729To1920ProjectedCert1920 m k (by omega) hhi hk hcut

#print axioms source1729To1920Projected

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
