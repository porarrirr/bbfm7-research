import Swarm.Contributions.BBFM7CompactPackedState112

namespace Swarm.BBFM7.LazyCarry.CompactPilot
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem suffix112 : replay radix 1026 16 112 (mass 112) value112 = true := by
  decide +kernel

theorem suffix96 : replay radix 1026 32 96 (mass 96) value96 = true := by
  apply appendAccepted radix 1026 16 16 96 (mass 96) value96 segment96
  rw [massStep96, step96]
  exact suffix112

theorem suffix80 : replay radix 1026 48 80 (mass 80) value80 = true := by
  apply appendAccepted radix 1026 16 32 80 (mass 80) value80 segment80
  rw [massStep80, step80]
  exact suffix96

theorem suffix64 : replay radix 1026 64 64 (mass 64) value64 = true := by
  apply appendAccepted radix 1026 16 48 64 (mass 64) value64 segment64
  rw [massStep64, step64]
  exact suffix80

theorem suffix48 : replay radix 1026 80 48 (mass 48) value48 = true := by
  apply appendAccepted radix 1026 16 64 48 (mass 48) value48 segment48
  rw [massStep48, step48]
  exact suffix64

theorem suffix32 : replay radix 1026 96 32 (mass 32) value32 = true := by
  apply appendAccepted radix 1026 16 80 32 (mass 32) value32 segment32
  rw [massStep32, step32]
  exact suffix48

theorem suffix16 : replay radix 1026 112 16 (mass 16) value16 = true := by
  apply appendAccepted radix 1026 16 96 16 (mass 16) value16 segment16
  rw [massStep16, step16]
  exact suffix32

theorem suffix0 : replay radix 1026 128 0 (mass 0) value0 = true := by
  apply appendAccepted radix 1026 16 112 0 (mass 0) value0 segment0
  rw [massStep0, step0]
  exact suffix16

theorem closed128 : rangeCertificate 0 128 512 1026 8 = true := suffix0

end Swarm.BBFM7.LazyCarry.CompactPilot

#print axioms Swarm.BBFM7.LazyCarry.CompactPilot.closed128
