import Swarm.Contributions.BBFM7LazyCarryRange2047

namespace Swarm.BBFM7.LazyCarry
set_option maxHeartbeats 0

/-- Entire reduced finite bridge. There is no acceptance hypothesis;
all sixteen actual closed decisions are imported. -/
theorem even_through2047 (m k : ℕ) (hm : 3≤m) (hhi : m≤2047) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  by_cases h128 : m≤128
  · exact rangeCertificate_sound 0 128 512 1026 8 (by decide) accept128 m k hm (by omega) h128 hk
  by_cases h256 : m≤256
  · exact rangeCertificate_sound 128 256 1024 2306 9 (by decide) accept256 m k hm (by omega) h256 hk
  by_cases h384 : m≤384
  · exact rangeCertificate_sound 256 384 1536 3330 9 (by decide) accept384 m k hm (by omega) h384 hk
  by_cases h512 : m≤512
  · exact rangeCertificate_sound 384 512 2048 5122 10 (by decide) accept512 m k hm (by omega) h512 hk
  by_cases h640 : m≤640
  · exact rangeCertificate_sound 512 640 2560 6146 10 (by decide) accept640 m k hm (by omega) h640 hk
  by_cases h768 : m≤768
  · exact rangeCertificate_sound 640 768 3072 7426 10 (by decide) accept768 m k hm (by omega) h768 hk
  by_cases h896 : m≤896
  · exact rangeCertificate_sound 768 896 3584 8450 10 (by decide) accept896 m k hm (by omega) h896 hk
  by_cases h1024 : m≤1024
  · exact rangeCertificate_sound 896 1024 4096 11266 11 (by decide) accept1024 m k hm (by omega) h1024 hk
  by_cases h1152 : m≤1152
  · exact rangeCertificate_sound 1024 1152 4608 12290 11 (by decide) accept1152 m k hm (by omega) h1152 hk
  by_cases h1280 : m≤1280
  · exact rangeCertificate_sound 1152 1280 5120 13570 11 (by decide) accept1280 m k hm (by omega) h1280 hk
  by_cases h1408 : m≤1408
  · exact rangeCertificate_sound 1280 1408 5632 14594 11 (by decide) accept1408 m k hm (by omega) h1408 hk
  by_cases h1536 : m≤1536
  · exact rangeCertificate_sound 1408 1536 6144 16386 11 (by decide) accept1536 m k hm (by omega) h1536 hk
  by_cases h1664 : m≤1664
  · exact rangeCertificate_sound 1536 1664 6656 17410 11 (by decide) accept1664 m k hm (by omega) h1664 hk
  by_cases h1792 : m≤1792
  · exact rangeCertificate_sound 1664 1792 7168 18690 11 (by decide) accept1792 m k hm (by omega) h1792 hk
  by_cases h1920 : m≤1920
  · exact rangeCertificate_sound 1792 1920 7680 19714 11 (by decide) accept1920 m k hm (by omega) h1920 hk
  exact rangeCertificate_sound 1920 2047 8192 20483 11 (by decide) accept2047 m k hm (by omega) hhi hk

theorem source_through4095 (n k : ℕ) (hn : 6≤n) (hhi : n≤4095) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact even_through2047 (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.source_through4095
