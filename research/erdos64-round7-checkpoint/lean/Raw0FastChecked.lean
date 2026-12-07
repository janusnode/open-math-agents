import Raw0FastInputs
namespace FullTurnCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw0_fast_checked :
    checkStates raw0NextTargets rawPatch0.target.edges raw0FastEnumeration
      raw0CertificateChars=some [] := by
  rw [raw0_edge_values]
  decide +kernel
#print axioms raw0_fast_checked
end FullTurnCertificate
