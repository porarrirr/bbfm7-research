import Swarm.Contributions.BBFM7BellmanPolarReplay

namespace Swarm.BBFM7.BellmanPolarReplay
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem d8_checked : checkD 8=true := by decide +kernel
theorem margin8_checked : checkMargin 8=true := by decide +kernel
theorem d9_checked : checkD 9=true := by decide +kernel
theorem margin9_checked : checkMargin 9=true := by decide +kernel
theorem d10_checked : checkD 10=true := by decide +kernel
theorem margin10_checked : checkMargin 10=true := by decide +kernel
theorem d11_checked : checkD 11=true := by decide +kernel
theorem margin11_checked : checkMargin 11=true := by decide +kernel
theorem d12_checked : checkD 12=true := by decide +kernel
theorem margin12_checked : checkMargin 12=true := by decide +kernel
theorem d13_checked : checkD 13=true := by decide +kernel
theorem margin13_checked : checkMargin 13=true := by decide +kernel
theorem d14_checked : checkD 14=true := by decide +kernel
theorem margin14_checked : checkMargin 14=true := by decide +kernel
theorem d15_checked : checkD 15=true := by decide +kernel
theorem margin15_checked : checkMargin 15=true := by decide +kernel

end Swarm.BBFM7.BellmanPolarReplay
