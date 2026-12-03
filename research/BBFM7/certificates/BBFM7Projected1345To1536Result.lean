import BBFM7Projected1345To1536Window1360
import BBFM7Projected1345To1536Window1376
import BBFM7Projected1345To1536Window1392
import BBFM7Projected1345To1536Window1408
import BBFM7Projected1345To1536Window1424
import BBFM7Projected1345To1536Window1440
import BBFM7Projected1345To1536Window1456
import BBFM7Projected1345To1536Window1472
import BBFM7Projected1345To1536Window1488
import BBFM7Projected1345To1536Window1504
import BBFM7Projected1345To1536Window1520
import BBFM7Projected1345To1536Window1536

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1345To1536ProjectedRep1344 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1344.Rep 8174 6170 1344 11 :=
  project_rep (by decide) h

theorem p1345To1536ProjectedRep1360 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1360.Rep 8174 6170 1360 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1344 h) (by decide) p1345To1536ProjectedEdge1360

theorem p1345To1536ProjectedRep1376 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1376.Rep 8174 6170 1376 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1360 h) (by decide) p1345To1536ProjectedEdge1376

theorem p1345To1536ProjectedRep1392 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1392.Rep 8174 6170 1392 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1376 h) (by decide) p1345To1536ProjectedEdge1392

theorem p1345To1536ProjectedRep1408 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1408.Rep 8174 6170 1408 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1392 h) (by decide) p1345To1536ProjectedEdge1408

theorem p1345To1536ProjectedRep1424 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1424.Rep 8174 6170 1424 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1408 h) (by decide) p1345To1536ProjectedEdge1424

theorem p1345To1536ProjectedRep1440 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1440.Rep 8174 6170 1440 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1424 h) (by decide) p1345To1536ProjectedEdge1440

theorem p1345To1536ProjectedRep1456 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1456.Rep 8174 6170 1456 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1440 h) (by decide) p1345To1536ProjectedEdge1456

theorem p1345To1536ProjectedRep1472 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1472.Rep 8174 6170 1472 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1456 h) (by decide) p1345To1536ProjectedEdge1472

theorem p1345To1536ProjectedRep1488 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1488.Rep 8174 6170 1488 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1472 h) (by decide) p1345To1536ProjectedEdge1488

theorem p1345To1536ProjectedRep1504 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1504.Rep 8174 6170 1504 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1488 h) (by decide) p1345To1536ProjectedEdge1504

theorem p1345To1536ProjectedRep1520 (h : p2047To2047State1344.Rep 8174 9014 1344 11) :
    p1345To1536ProjectedState1520.Rep 8174 6170 1520 11 :=
  checkpoint_rep (p1345To1536ProjectedRep1504 h) (by decide) p1345To1536ProjectedEdge1520

theorem source1345To1536Projected (h : p2047To2047State1344.Rep 8174 9014 1344 11)
    (m k : ℕ) (hlo : 1344 < m) (hhi : m ≤ 1536) (hk : 1 ≤ k)
    (hcut : k < finiteCut m) : Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hb : m ≤ 1360
  · exact block_sound (p1345To1536ProjectedRep1344 h) (by decide) p1345To1536ProjectedCert1360 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1376
  · exact block_sound (p1345To1536ProjectedRep1360 h) (by decide) p1345To1536ProjectedCert1376 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1392
  · exact block_sound (p1345To1536ProjectedRep1376 h) (by decide) p1345To1536ProjectedCert1392 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1408
  · exact block_sound (p1345To1536ProjectedRep1392 h) (by decide) p1345To1536ProjectedCert1408 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1424
  · exact block_sound (p1345To1536ProjectedRep1408 h) (by decide) p1345To1536ProjectedCert1424 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1440
  · exact block_sound (p1345To1536ProjectedRep1424 h) (by decide) p1345To1536ProjectedCert1440 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1456
  · exact block_sound (p1345To1536ProjectedRep1440 h) (by decide) p1345To1536ProjectedCert1456 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1472
  · exact block_sound (p1345To1536ProjectedRep1456 h) (by decide) p1345To1536ProjectedCert1472 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1488
  · exact block_sound (p1345To1536ProjectedRep1472 h) (by decide) p1345To1536ProjectedCert1488 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1504
  · exact block_sound (p1345To1536ProjectedRep1488 h) (by decide) p1345To1536ProjectedCert1504 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1520
  · exact block_sound (p1345To1536ProjectedRep1504 h) (by decide) p1345To1536ProjectedCert1520 m k (by omega) hb hk hcut
  exact block_sound (p1345To1536ProjectedRep1520 h) (by decide) p1345To1536ProjectedCert1536 m k (by omega) hhi hk hcut

#print axioms source1345To1536Projected

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
