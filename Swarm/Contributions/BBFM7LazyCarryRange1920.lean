import Swarm.Contributions.BBFM7LazyCarryRange1792

namespace Swarm.BBFM7.LazyCarry
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Concrete closed range acceptance, with its own sufficient radix.
Serial module dependencies keep large range builds from competing
for the same kernel memory. -/
theorem accept1920 : rangeCertificate 1792 1920 7680 19714 11=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

end Swarm.BBFM7.LazyCarry
