import BBFM7Resume2047To2047Edge672
import BBFM7Resume2047To2047Edge768
import BBFM7Resume2047To2047Edge864
import BBFM7Resume2047To2047Edge960
import BBFM7Resume2047To2047Edge1152
import BBFM7Resume2047To2047Edge1248
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Rep672 : p2047To2047State672.Rep 8174 9014 672 11 :=
  checkpoint_rep
    p2047To2047Rep576 (by decide) p2047To2047Transition672

theorem p2047To2047Rep768 : p2047To2047State768.Rep 8174 9014 768 11 :=
  predecoded_checkpoint_rep
    p2047To2047Rep672 (by decide) p2047To2047Transition768

theorem p2047To2047Rep864 : p2047To2047State864.Rep 8174 9014 864 11 :=
  checkpoint_rep
    p2047To2047Rep768 (by decide) p2047To2047Transition864

theorem p2047To2047Rep960 : p2047To2047State960.Rep 8174 9014 960 11 :=
  checkpoint_rep
    p2047To2047Rep864 (by decide) p2047To2047Transition960

theorem p2047To2047Rep1152 : p2047To2047State1152.Rep 8174 9014 1152 11 :=
  checkpoint_rep
    p2047To2047Rep960 (by decide) p2047To2047Transition1152

theorem p2047To2047Rep1248 : p2047To2047State1248.Rep 8174 9014 1248 11 :=
  checkpoint_rep
    p2047To2047Rep1152 (by decide) p2047To2047Transition1248

#print axioms p2047To2047Rep1248
end Swarm.BBFM7.LazyCarry.BitReplay.Resume
