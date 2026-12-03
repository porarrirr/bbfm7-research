import BBFM7Resume2047To2047Prefix1248
import BBFM7Resume2047To2047Edge1344
import BBFM7Resume2047To2047Edge1536
import BBFM7Resume2047To2047Edge1632
import BBFM7Resume2047To2047Edge1728
import BBFM7Resume2047To2047Edge1920
import BBFM7Resume2047To2047Edge2046
noncomputable section
namespace Swarm.BBFM7.LazyCarry.BitReplay.Resume
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem p2047To2047Rep1344 : p2047To2047State1344.Rep 8174 9014 1344 11 :=
  checkpoint_rep
    p2047To2047Rep1248 (by decide) p2047To2047Transition1344

theorem p2047To2047Rep1536 : p2047To2047State1536.Rep 8174 9014 1536 11 :=
  checkpoint_rep
    p2047To2047Rep1344 (by decide) p2047To2047Transition1536

theorem p2047To2047Rep1632 : p2047To2047State1632.Rep 8174 9014 1632 11 :=
  checkpoint_rep
    p2047To2047Rep1536 (by decide) p2047To2047Transition1632

theorem p2047To2047Rep1728 : p2047To2047State1728.Rep 8174 9014 1728 11 :=
  checkpoint_rep
    p2047To2047Rep1632 (by decide) p2047To2047Transition1728

theorem p2047To2047Rep1920 : p2047To2047State1920.Rep 8174 9014 1920 11 :=
  checkpoint_rep
    p2047To2047Rep1728 (by decide) p2047To2047Transition1920

theorem p2047To2047Rep2046 : p2047To2047State2046.Rep 8174 9014 2046 11 :=
  strict_checkpoint_rep
    p2047To2047Rep1920 (by decide) p2047To2047Transition2046

end Swarm.BBFM7.LazyCarry.BitReplay.Resume
