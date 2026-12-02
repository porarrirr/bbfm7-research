import Swarm.Contributions.BBFM7LazyCarryRange1664

namespace Swarm.BBFM7.LazyCarry
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Concrete closed range acceptance, with its own sufficient radix.
Serial module dependencies keep large range builds from competing
for the same kernel memory. -/
theorem accept1792 : rangeCertificate 1664 1792 7168 18690 11=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

end Swarm.BBFM7.LazyCarry
