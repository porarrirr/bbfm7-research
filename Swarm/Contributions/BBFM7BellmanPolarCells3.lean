import Swarm.Contributions.BBFM7BellmanPolarReplay

namespace Swarm.BBFM7.BellmanPolarReplay
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem d24_checked : checkD 24=true := by decide +kernel
theorem margin24_checked : checkMargin 24=true := by decide +kernel
theorem d25_checked : checkD 25=true := by decide +kernel
theorem margin25_checked : checkMargin 25=true := by decide +kernel
theorem d26_checked : checkD 26=true := by decide +kernel
theorem margin26_checked : checkMargin 26=true := by decide +kernel
theorem d27_checked : checkD 27=true := by decide +kernel
theorem margin27_checked : checkMargin 27=true := by decide +kernel
theorem d28_checked : checkD 28=true := by decide +kernel
theorem margin28_checked : checkMargin 28=true := by decide +kernel
theorem d29_checked : checkD 29=true := by decide +kernel
theorem margin29_checked : checkMargin 29=true := by decide +kernel
theorem d30_checked : checkD 30=true := by decide +kernel
theorem margin30_checked : checkMargin 30=true := by decide +kernel
theorem d31_checked : checkD 31=true := by decide +kernel
theorem margin31_checked : checkMargin 31=true := by decide +kernel

end Swarm.BBFM7.BellmanPolarReplay
