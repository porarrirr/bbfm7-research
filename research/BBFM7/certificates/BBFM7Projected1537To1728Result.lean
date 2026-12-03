import BBFM7Projected1537To1728Window1552
import BBFM7Projected1537To1728Window1568
import BBFM7Projected1537To1728Window1584
import BBFM7Projected1537To1728Window1600
import BBFM7Projected1537To1728Window1616
import BBFM7Projected1537To1728Window1632
import BBFM7Projected1537To1728Window1648
import BBFM7Projected1537To1728Window1664
import BBFM7Projected1537To1728Window1680
import BBFM7Projected1537To1728Window1696
import BBFM7Projected1537To1728Window1712
import BBFM7Projected1537To1728Window1728

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1537To1728ProjectedRep1536 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1536.Rep 8174 7226 1536 11 :=
  project_rep (by decide) h

theorem p1537To1728ProjectedRep1552 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1552.Rep 8174 7226 1552 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1536 h) (by decide) p1537To1728ProjectedEdge1552

theorem p1537To1728ProjectedRep1568 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1568.Rep 8174 7226 1568 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1552 h) (by decide) p1537To1728ProjectedEdge1568

theorem p1537To1728ProjectedRep1584 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1584.Rep 8174 7226 1584 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1568 h) (by decide) p1537To1728ProjectedEdge1584

theorem p1537To1728ProjectedRep1600 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1600.Rep 8174 7226 1600 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1584 h) (by decide) p1537To1728ProjectedEdge1600

theorem p1537To1728ProjectedRep1616 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1616.Rep 8174 7226 1616 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1600 h) (by decide) p1537To1728ProjectedEdge1616

theorem p1537To1728ProjectedRep1632 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1632.Rep 8174 7226 1632 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1616 h) (by decide) p1537To1728ProjectedEdge1632

theorem p1537To1728ProjectedRep1648 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1648.Rep 8174 7226 1648 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1632 h) (by decide) p1537To1728ProjectedEdge1648

theorem p1537To1728ProjectedRep1664 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1664.Rep 8174 7226 1664 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1648 h) (by decide) p1537To1728ProjectedEdge1664

theorem p1537To1728ProjectedRep1680 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1680.Rep 8174 7226 1680 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1664 h) (by decide) p1537To1728ProjectedEdge1680

theorem p1537To1728ProjectedRep1696 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1696.Rep 8174 7226 1696 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1680 h) (by decide) p1537To1728ProjectedEdge1696

theorem p1537To1728ProjectedRep1712 (h : p2047To2047State1536.Rep 8174 9014 1536 11) :
    p1537To1728ProjectedState1712.Rep 8174 7226 1712 11 :=
  checkpoint_rep (p1537To1728ProjectedRep1696 h) (by decide) p1537To1728ProjectedEdge1712

theorem source1537To1728Projected (h : p2047To2047State1536.Rep 8174 9014 1536 11)
    (m k : ℕ) (hlo : 1536 < m) (hhi : m ≤ 1728) (hk : 1 ≤ k)
    (hcut : k < finiteCut m) : Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hb : m ≤ 1552
  · exact block_sound (p1537To1728ProjectedRep1536 h) (by decide) p1537To1728ProjectedCert1552 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1568
  · exact block_sound (p1537To1728ProjectedRep1552 h) (by decide) p1537To1728ProjectedCert1568 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1584
  · exact block_sound (p1537To1728ProjectedRep1568 h) (by decide) p1537To1728ProjectedCert1584 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1600
  · exact block_sound (p1537To1728ProjectedRep1584 h) (by decide) p1537To1728ProjectedCert1600 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1616
  · exact block_sound (p1537To1728ProjectedRep1600 h) (by decide) p1537To1728ProjectedCert1616 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1632
  · exact block_sound (p1537To1728ProjectedRep1616 h) (by decide) p1537To1728ProjectedCert1632 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1648
  · exact block_sound (p1537To1728ProjectedRep1632 h) (by decide) p1537To1728ProjectedCert1648 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1664
  · exact block_sound (p1537To1728ProjectedRep1648 h) (by decide) p1537To1728ProjectedCert1664 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1680
  · exact block_sound (p1537To1728ProjectedRep1664 h) (by decide) p1537To1728ProjectedCert1680 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1696
  · exact block_sound (p1537To1728ProjectedRep1680 h) (by decide) p1537To1728ProjectedCert1696 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1712
  · exact block_sound (p1537To1728ProjectedRep1696 h) (by decide) p1537To1728ProjectedCert1712 m k (by omega) hb hk hcut
  exact block_sound (p1537To1728ProjectedRep1712 h) (by decide) p1537To1728ProjectedCert1728 m k (by omega) hhi hk hcut

#print axioms source1537To1728Projected

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
