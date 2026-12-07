import Raw0ParsedViaOfList
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem raw0_edge_values : rawPatch0.target.edges=raw0EdgeValues := by rfl
#print axioms raw0_edge_values
end FullTurnCertificate
