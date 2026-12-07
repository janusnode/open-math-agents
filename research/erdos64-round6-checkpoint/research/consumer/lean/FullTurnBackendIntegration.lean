import FullTurnEnumeration
import FullTurnNatAdapter
import FullTurnRawNextChecks
import FullTurnDecodedMilestone

/-! Coherent helper dependencies for universal contacts, positive next-patch
checks, and rejecting witnesses in one Lean environment. -/

#check FullTurnCertificate.enumerateContacts_complete
#check FullTurnCertificate.nat_extension_realization
#check FullTurnCertificate.rawPatches_positive
#check FullTurnCertificate.rawNext_copy
#print axioms FullTurnCertificate.auditedFinal_cycle32
