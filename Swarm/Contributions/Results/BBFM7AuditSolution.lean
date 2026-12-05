import Swarm.Contributions.Results.BBFM7AuditPaperStatement
import Swarm.Contributions.Results.BBFM7

namespace BBFM7PaperAudit

/-- The log-concavity conjecture as formulated in the paper. -/
theorem paperConjecture7_proved : PaperConjecture7 :=
  paperConjecture7_iff_registered.mpr Swarm.Results.BBFM7.proof

end BBFM7PaperAudit

#print axioms BBFM7PaperAudit.paperConjecture7_proved
