import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell0
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell1
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell2
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell3
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell4
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell5
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell6
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell7
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell8
import Swarm.Contributions.BBFM7AdaptiveScalarCertificateCell9

namespace Swarm.BBFM7.AdaptiveScalarCertificate

theorem cert_all (j : ℕ) (hj : j < 10) : Cert (data j) := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Cell0.certified
  · exact Cell1.certified
  · exact Cell2.certified
  · exact Cell3.certified
  · exact Cell4.certified
  · exact Cell5.certified
  · exact Cell6.certified
  · exact Cell7.certified
  · exact Cell8.certified
  · exact Cell9.certified

end Swarm.BBFM7.AdaptiveScalarCertificate

#print axioms Swarm.BBFM7.AdaptiveScalarCertificate.cert_all
