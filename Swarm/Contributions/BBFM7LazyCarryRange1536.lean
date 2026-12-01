import Swarm.Contributions.BBFM7LazyCarryRange1408

namespace Swarm.BBFM7.LazyCarry
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Concrete closed range acceptance, with its own sufficient radix.
Serial module dependencies keep large range builds from competing
for the same kernel memory. -/
theorem accept1536 : rangeCertificate 1408 1536 6144 16386 11=true := by
  rw [rangeCertificate_eq_exact]
  decide +kernel

end Swarm.BBFM7.LazyCarry
