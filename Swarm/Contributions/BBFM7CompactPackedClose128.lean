import Swarm.Contributions.BBFM7CompactPackedState128

namespace Swarm.BBFM7.LazyCarry.CompactPilot
set_option maxRecDepth 1000000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 0

theorem suffix124 : replay radix 1026 4 124 (mass 124) value124 = true := segment124

theorem suffix120 : replay radix 1026 8 120 (mass 120) value120 = true := by
  apply appendAccepted radix 1026 4 4 120 (mass 120) value120 segment120
  rw [advanceMass120, advanceValue120]
  exact suffix124

theorem suffix116 : replay radix 1026 12 116 (mass 116) value116 = true := by
  apply appendAccepted radix 1026 4 8 116 (mass 116) value116 segment116
  rw [advanceMass116, advanceValue116]
  exact suffix120

theorem suffix112 : replay radix 1026 16 112 (mass 112) value112 = true := by
  apply appendAccepted radix 1026 4 12 112 (mass 112) value112 segment112
  rw [advanceMass112, advanceValue112]
  exact suffix116

theorem suffix108 : replay radix 1026 20 108 (mass 108) value108 = true := by
  apply appendAccepted radix 1026 4 16 108 (mass 108) value108 segment108
  rw [advanceMass108, advanceValue108]
  exact suffix112

theorem suffix104 : replay radix 1026 24 104 (mass 104) value104 = true := by
  apply appendAccepted radix 1026 4 20 104 (mass 104) value104 segment104
  rw [advanceMass104, advanceValue104]
  exact suffix108

theorem suffix100 : replay radix 1026 28 100 (mass 100) value100 = true := by
  apply appendAccepted radix 1026 4 24 100 (mass 100) value100 segment100
  rw [advanceMass100, advanceValue100]
  exact suffix104

theorem suffix96 : replay radix 1026 32 96 (mass 96) value96 = true := by
  apply appendAccepted radix 1026 4 28 96 (mass 96) value96 segment96
  rw [advanceMass96, advanceValue96]
  exact suffix100

theorem suffix92 : replay radix 1026 36 92 (mass 92) value92 = true := by
  apply appendAccepted radix 1026 4 32 92 (mass 92) value92 segment92
  rw [advanceMass92, advanceValue92]
  exact suffix96

theorem suffix88 : replay radix 1026 40 88 (mass 88) value88 = true := by
  apply appendAccepted radix 1026 4 36 88 (mass 88) value88 segment88
  rw [advanceMass88, advanceValue88]
  exact suffix92

theorem suffix84 : replay radix 1026 44 84 (mass 84) value84 = true := by
  apply appendAccepted radix 1026 4 40 84 (mass 84) value84 segment84
  rw [advanceMass84, advanceValue84]
  exact suffix88

theorem suffix80 : replay radix 1026 48 80 (mass 80) value80 = true := by
  apply appendAccepted radix 1026 4 44 80 (mass 80) value80 segment80
  rw [advanceMass80, advanceValue80]
  exact suffix84

theorem suffix76 : replay radix 1026 52 76 (mass 76) value76 = true := by
  apply appendAccepted radix 1026 4 48 76 (mass 76) value76 segment76
  rw [advanceMass76, advanceValue76]
  exact suffix80

theorem suffix72 : replay radix 1026 56 72 (mass 72) value72 = true := by
  apply appendAccepted radix 1026 4 52 72 (mass 72) value72 segment72
  rw [advanceMass72, advanceValue72]
  exact suffix76

theorem suffix68 : replay radix 1026 60 68 (mass 68) value68 = true := by
  apply appendAccepted radix 1026 4 56 68 (mass 68) value68 segment68
  rw [advanceMass68, advanceValue68]
  exact suffix72

theorem suffix64 : replay radix 1026 64 64 (mass 64) value64 = true := by
  apply appendAccepted radix 1026 4 60 64 (mass 64) value64 segment64
  rw [advanceMass64, advanceValue64]
  exact suffix68

theorem suffix60 : replay radix 1026 68 60 (mass 60) value60 = true := by
  apply appendAccepted radix 1026 4 64 60 (mass 60) value60 segment60
  rw [advanceMass60, advanceValue60]
  exact suffix64

theorem suffix56 : replay radix 1026 72 56 (mass 56) value56 = true := by
  apply appendAccepted radix 1026 4 68 56 (mass 56) value56 segment56
  rw [advanceMass56, advanceValue56]
  exact suffix60

theorem suffix52 : replay radix 1026 76 52 (mass 52) value52 = true := by
  apply appendAccepted radix 1026 4 72 52 (mass 52) value52 segment52
  rw [advanceMass52, advanceValue52]
  exact suffix56

theorem suffix48 : replay radix 1026 80 48 (mass 48) value48 = true := by
  apply appendAccepted radix 1026 4 76 48 (mass 48) value48 segment48
  rw [advanceMass48, advanceValue48]
  exact suffix52

theorem suffix44 : replay radix 1026 84 44 (mass 44) value44 = true := by
  apply appendAccepted radix 1026 4 80 44 (mass 44) value44 segment44
  rw [advanceMass44, advanceValue44]
  exact suffix48

theorem suffix40 : replay radix 1026 88 40 (mass 40) value40 = true := by
  apply appendAccepted radix 1026 4 84 40 (mass 40) value40 segment40
  rw [advanceMass40, advanceValue40]
  exact suffix44

theorem suffix36 : replay radix 1026 92 36 (mass 36) value36 = true := by
  apply appendAccepted radix 1026 4 88 36 (mass 36) value36 segment36
  rw [advanceMass36, advanceValue36]
  exact suffix40

theorem suffix32 : replay radix 1026 96 32 (mass 32) value32 = true := by
  apply appendAccepted radix 1026 4 92 32 (mass 32) value32 segment32
  rw [advanceMass32, advanceValue32]
  exact suffix36

theorem suffix28 : replay radix 1026 100 28 (mass 28) value28 = true := by
  apply appendAccepted radix 1026 4 96 28 (mass 28) value28 segment28
  rw [advanceMass28, advanceValue28]
  exact suffix32

theorem suffix24 : replay radix 1026 104 24 (mass 24) value24 = true := by
  apply appendAccepted radix 1026 4 100 24 (mass 24) value24 segment24
  rw [advanceMass24, advanceValue24]
  exact suffix28

theorem suffix20 : replay radix 1026 108 20 (mass 20) value20 = true := by
  apply appendAccepted radix 1026 4 104 20 (mass 20) value20 segment20
  rw [advanceMass20, advanceValue20]
  exact suffix24

theorem suffix16 : replay radix 1026 112 16 (mass 16) value16 = true := by
  apply appendAccepted radix 1026 4 108 16 (mass 16) value16 segment16
  rw [advanceMass16, advanceValue16]
  exact suffix20

theorem suffix12 : replay radix 1026 116 12 (mass 12) value12 = true := by
  apply appendAccepted radix 1026 4 112 12 (mass 12) value12 segment12
  rw [advanceMass12, advanceValue12]
  exact suffix16

theorem suffix8 : replay radix 1026 120 8 (mass 8) value8 = true := by
  apply appendAccepted radix 1026 4 116 8 (mass 8) value8 segment8
  rw [advanceMass8, advanceValue8]
  exact suffix12

theorem suffix4 : replay radix 1026 124 4 (mass 4) value4 = true := by
  apply appendAccepted radix 1026 4 120 4 (mass 4) value4 segment4
  rw [advanceMass4, advanceValue4]
  exact suffix8

theorem suffix0 : replay radix 1026 128 0 (mass 0) value0 = true := by
  apply appendAccepted radix 1026 4 124 0 (mass 0) value0 segment0
  rw [advanceMass0, advanceValue0]
  exact suffix4

theorem closed128 : rangeCertificate 0 128 512 1026 8 = true := suffix0

end Swarm.BBFM7.LazyCarry.CompactPilot

#print axioms Swarm.BBFM7.LazyCarry.CompactPilot.closed128

namespace Swarm.BBFM7.LazyCarry

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- A concrete closed decision; no certificate hypothesis. -/
theorem accept128 : rangeCertificate 0 128 512 1026 8=true := by
  exact CompactPilot.closed128

theorem source_through257 (n k : ℕ) (hn : 6≤n) (hhi : n≤257) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact rangeCertificate_sound 0 128 512 1026 8 (by decide) accept128
    (n/2) k (by omega) (by omega) (by omega) hk

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.source_through257
