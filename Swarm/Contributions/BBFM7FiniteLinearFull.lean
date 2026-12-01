import Swarm.Contributions.BBFM7FiniteLinearRange128
import Swarm.Contributions.BBFM7FiniteLinearRange256
import Swarm.Contributions.BBFM7FiniteLinearRange384
import Swarm.Contributions.BBFM7FiniteLinearRange512
import Swarm.Contributions.BBFM7FiniteLinearRange640
import Swarm.Contributions.BBFM7FiniteLinearRange768
import Swarm.Contributions.BBFM7FiniteLinearRange896
import Swarm.Contributions.BBFM7FiniteLinearRange1024
import Swarm.Contributions.BBFM7FiniteLinearRange1152
import Swarm.Contributions.BBFM7FiniteLinearRange1280
import Swarm.Contributions.BBFM7FiniteLinearRange1408
import Swarm.Contributions.BBFM7FiniteLinearRange1536
import Swarm.Contributions.BBFM7FiniteLinearRange1664
import Swarm.Contributions.BBFM7FiniteLinearRange1792
import Swarm.Contributions.BBFM7FiniteLinearRange1920
import Swarm.Contributions.BBFM7FiniteLinearRange2047

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.BBFM7.FiniteLinearGuard

/-- Full reduced finite bridge: all 2045 even source rows and every index.
This is a closed proof attempt, not a claimed kernel-accepted theorem
until exact-head Research verification has succeeded. -/
theorem even_through4094 (m k : ℕ) (hm : 3≤m) (hhi : m≤2047) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  by_cases h128 : m≤128
  · exact rangeCertificate_sound 0 128 640 1026 9 (by decide) (by decide) range_0_128 m k hm (by omega) (by omega) hk
  ·
    by_cases h256 : m≤256
    · exact rangeCertificate_sound 128 256 1152 2306 10 (by decide) (by decide) range_128_256 m k hm (by omega) (by omega) hk
    ·
      by_cases h384 : m≤384
      · exact rangeCertificate_sound 256 384 1664 3330 10 (by decide) (by decide) range_256_384 m k hm (by omega) (by omega) hk
      ·
        by_cases h512 : m≤512
        · exact rangeCertificate_sound 384 512 2176 5122 11 (by decide) (by decide) range_384_512 m k hm (by omega) (by omega) hk
        ·
          by_cases h640 : m≤640
          · exact rangeCertificate_sound 512 640 2688 6146 11 (by decide) (by decide) range_512_640 m k hm (by omega) (by omega) hk
          ·
            by_cases h768 : m≤768
            · exact rangeCertificate_sound 640 768 3200 7426 11 (by decide) (by decide) range_640_768 m k hm (by omega) (by omega) hk
            ·
              by_cases h896 : m≤896
              · exact rangeCertificate_sound 768 896 3712 8450 11 (by decide) (by decide) range_768_896 m k hm (by omega) (by omega) hk
              ·
                by_cases h1024 : m≤1024
                · exact rangeCertificate_sound 896 1024 4224 11266 12 (by decide) (by decide) range_896_1024 m k hm (by omega) (by omega) hk
                ·
                  by_cases h1152 : m≤1152
                  · exact rangeCertificate_sound 1024 1152 4736 12290 12 (by decide) (by decide) range_1024_1152 m k hm (by omega) (by omega) hk
                  ·
                    by_cases h1280 : m≤1280
                    · exact rangeCertificate_sound 1152 1280 5248 13570 12 (by decide) (by decide) range_1152_1280 m k hm (by omega) (by omega) hk
                    ·
                      by_cases h1408 : m≤1408
                      · exact rangeCertificate_sound 1280 1408 5760 14594 12 (by decide) (by decide) range_1280_1408 m k hm (by omega) (by omega) hk
                      ·
                        by_cases h1536 : m≤1536
                        · exact rangeCertificate_sound 1408 1536 6272 16386 12 (by decide) (by decide) range_1408_1536 m k hm (by omega) (by omega) hk
                        ·
                          by_cases h1664 : m≤1664
                          · exact rangeCertificate_sound 1536 1664 6784 17410 12 (by decide) (by decide) range_1536_1664 m k hm (by omega) (by omega) hk
                          ·
                            by_cases h1792 : m≤1792
                            · exact rangeCertificate_sound 1664 1792 7296 18690 12 (by decide) (by decide) range_1664_1792 m k hm (by omega) (by omega) hk
                            ·
                              by_cases h1920 : m≤1920
                              · exact rangeCertificate_sound 1792 1920 7808 19714 12 (by decide) (by decide) range_1792_1920 m k hm (by omega) (by omega) hk
                              ·
                                exact rangeCertificate_sound 1920 2047 8320 20483 12 (by decide) (by decide) range_1920_2047 m k hm (by omega) (by omega) hk

theorem source_through4095 (n k : ℕ) (hn : 6≤n) (hhi : n≤4095) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [numB_reduce_half n]
  exact even_through4094 (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.FiniteLinearGuard

#print axioms Swarm.BBFM7.FiniteLinearGuard.even_through4094
#print axioms Swarm.BBFM7.FiniteLinearGuard.source_through4095
