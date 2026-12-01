import Swarm.Contributions.BBFM7BellmanPolarReplay

namespace Swarm.BBFM7.BellmanPolarReplay
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem d16_checked : checkD 16=true := by decide +kernel
theorem margin16_checked : checkMargin 16=true := by decide +kernel
theorem d17_checked : checkD 17=true := by decide +kernel
theorem margin17_checked : checkMargin 17=true := by decide +kernel
theorem d18_checked : checkD 18=true := by decide +kernel
theorem margin18_checked : checkMargin 18=true := by decide +kernel
theorem d19_checked : checkD 19=true := by decide +kernel
theorem margin19_checked : checkMargin 19=true := by decide +kernel
theorem d20_checked : checkD 20=true := by decide +kernel
theorem margin20_checked : checkMargin 20=true := by decide +kernel
theorem d21_checked : checkD 21=true := by decide +kernel
theorem margin21_checked : checkMargin 21=true := by decide +kernel
theorem d22_checked : checkD 22=true := by decide +kernel
theorem margin22_checked : checkMargin 22=true := by decide +kernel
theorem d23_checked : checkD 23=true := by decide +kernel
theorem margin23_checked : checkMargin 23=true := by decide +kernel

end Swarm.BBFM7.BellmanPolarReplay
