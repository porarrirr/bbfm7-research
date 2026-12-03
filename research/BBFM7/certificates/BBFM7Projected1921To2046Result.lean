import BBFM7Projected1921To2046Window1936
import BBFM7Projected1921To2046Window1952
import BBFM7Projected1921To2046Window1968
import BBFM7Projected1921To2046Window1984
import BBFM7Projected1921To2046Window2000
import BBFM7Projected1921To2046Window2016
import BBFM7Projected1921To2046Window2032
import BBFM7Projected1921To2046Window2046

namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p1921To2046ProjectedRep1920 (h : p2047To2047State1920.Rep 8174 9014 1920 11) :
    p1921To2046ProjectedState1920.Rep 8174 9013 1920 11 :=
  project_rep (by decide) h

theorem p1921To2046ProjectedRep1936 (h : p2047To2047State1920.Rep 8174 9014 1920 11) :
    p1921To2046ProjectedState1936.Rep 8174 9013 1936 11 :=
  checkpoint_rep (p1921To2046ProjectedRep1920 h) (by decide) p1921To2046ProjectedEdge1936

theorem p1921To2046ProjectedRep1952 (h : p2047To2047State1920.Rep 8174 9014 1920 11) :
    p1921To2046ProjectedState1952.Rep 8174 9013 1952 11 :=
  checkpoint_rep (p1921To2046ProjectedRep1936 h) (by decide) p1921To2046ProjectedEdge1952

theorem p1921To2046ProjectedRep1968 (h : p2047To2047State1920.Rep 8174 9014 1920 11) :
    p1921To2046ProjectedState1968.Rep 8174 9013 1968 11 :=
  checkpoint_rep (p1921To2046ProjectedRep1952 h) (by decide) p1921To2046ProjectedEdge1968

theorem p1921To2046ProjectedRep1984 (h : p2047To2047State1920.Rep 8174 9014 1920 11) :
    p1921To2046ProjectedState1984.Rep 8174 9013 1984 11 :=
  checkpoint_rep (p1921To2046ProjectedRep1968 h) (by decide) p1921To2046ProjectedEdge1984

theorem p1921To2046ProjectedRep2000 (h : p2047To2047State1920.Rep 8174 9014 1920 11) :
    p1921To2046ProjectedState2000.Rep 8174 9013 2000 11 :=
  checkpoint_rep (p1921To2046ProjectedRep1984 h) (by decide) p1921To2046ProjectedEdge2000

theorem p1921To2046ProjectedRep2016 (h : p2047To2047State1920.Rep 8174 9014 1920 11) :
    p1921To2046ProjectedState2016.Rep 8174 9013 2016 11 :=
  checkpoint_rep (p1921To2046ProjectedRep2000 h) (by decide) p1921To2046ProjectedEdge2016

theorem p1921To2046ProjectedRep2032 (h : p2047To2047State1920.Rep 8174 9014 1920 11) :
    p1921To2046ProjectedState2032.Rep 8174 9013 2032 11 :=
  checkpoint_rep (p1921To2046ProjectedRep2016 h) (by decide) p1921To2046ProjectedEdge2032

theorem source1921To2046Projected (h : p2047To2047State1920.Rep 8174 9014 1920 11)
    (m k : ℕ) (hlo : 1920 < m) (hhi : m ≤ 2046) (hk : 1 ≤ k)
    (hcut : k < finiteCut m) : Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  by_cases hb : m ≤ 1936
  · exact block_sound (p1921To2046ProjectedRep1920 h) (by decide) p1921To2046ProjectedCert1936 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1952
  · exact block_sound (p1921To2046ProjectedRep1936 h) (by decide) p1921To2046ProjectedCert1952 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1968
  · exact block_sound (p1921To2046ProjectedRep1952 h) (by decide) p1921To2046ProjectedCert1968 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 1984
  · exact block_sound (p1921To2046ProjectedRep1968 h) (by decide) p1921To2046ProjectedCert1984 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 2000
  · exact block_sound (p1921To2046ProjectedRep1984 h) (by decide) p1921To2046ProjectedCert2000 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 2016
  · exact block_sound (p1921To2046ProjectedRep2000 h) (by decide) p1921To2046ProjectedCert2016 m k (by omega) hb hk hcut
  by_cases hb : m ≤ 2032
  · exact block_sound (p1921To2046ProjectedRep2016 h) (by decide) p1921To2046ProjectedCert2032 m k (by omega) hb hk hcut
  exact block_sound (p1921To2046ProjectedRep2032 h) (by decide) p1921To2046ProjectedCert2046 m k (by omega) hhi hk hcut

#print axioms source1921To2046Projected

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
