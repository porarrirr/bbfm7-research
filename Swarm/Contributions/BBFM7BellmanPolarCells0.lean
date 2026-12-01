import Swarm.Contributions.BBFM7BellmanPolarReplay

namespace Swarm.BBFM7.BellmanPolarReplay
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem d0_checked : checkD 0=true := by decide +kernel
theorem margin0_checked : checkMargin 0=true := by decide +kernel
theorem d1_checked : checkD 1=true := by decide +kernel
theorem margin1_checked : checkMargin 1=true := by decide +kernel
theorem d2_checked : checkD 2=true := by decide +kernel
theorem margin2_checked : checkMargin 2=true := by decide +kernel
theorem d3_checked : checkD 3=true := by decide +kernel
theorem margin3_checked : checkMargin 3=true := by decide +kernel
theorem d4_checked : checkD 4=true := by decide +kernel
theorem margin4_checked : checkMargin 4=true := by decide +kernel
theorem d5_checked : checkD 5=true := by decide +kernel
theorem margin5_checked : checkMargin 5=true := by decide +kernel
theorem d6_checked : checkD 6=true := by decide +kernel
theorem margin6_checked : checkMargin 6=true := by decide +kernel
theorem d7_checked : checkD 7=true := by decide +kernel
theorem margin7_checked : checkMargin 7=true := by decide +kernel

end Swarm.BBFM7.BellmanPolarReplay
