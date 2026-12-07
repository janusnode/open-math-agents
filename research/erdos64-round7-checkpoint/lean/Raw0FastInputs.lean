import Raw0PositiveHops
import FullTurnRawFastCertificate
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw0NeighborValues : Array ℕ := #[1,11,20,0,2,21,1,3,12,2,4,37,3,5,63,4,6,63,5,7,63,6,8,63,7,9,63,8,10,63,9,11,63,0,10,29,2,13,63,12,14,63,13,15,63,14,16,63,15,17,63,16,18,63,17,19,63,18,20,63,0,19,63,1,22,30,21,23,63,22,24,63,23,25,63,24,26,63,25,27,63,26,28,63,27,29,63,11,28,63,21,31,63,30,32,63,31,33,63,32,34,63,33,35,63,34,36,63,35,37,63,3,36,63]
def raw0FastNeighbors : Fin 38 → Finset (Fin 38) := hintedNeighbors raw0NeighborValues
def raw0FastOracle : Fin 38 → Fin 38 → Option (List (Fin 38)) :=
  hintOracle (hintedHopRows raw0HopRows)
theorem raw0_fast_neighbors_valid :
    neighborHintsValid (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges)
      raw0FastNeighbors := by
  change neighborHintsValid (natEdgeGraph 38 rawPatch0.target.edges) raw0FastNeighbors
  rw [raw0_edge_values]
  decide +kernel
#print axioms raw0_fast_neighbors_valid
def raw0NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw0CertificateChars : List Char := ['D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','C','W','0','1','L','U','V','W','X','Y','Z','a','b','3','2','C','D','E','F','G','H','I','J','K','f','g','h','i','j','k','l','m','T','B','C','G','L','M','N','O','P','Q','R','S','T','m','l','k','X','W','V','U','C','G','3','4','5','6','7','8','9','A','B','T','m','l','k','Z','a','b','C','G','3','4','5','6','7','8','9','A','B','T','m','l','Y','Z','a','b','C','G','3','4','5','6','7','8','9','A','B','T','m','l','Y','Z','a','b','C','W','0','1','L','U','V','W','X','Y','Z','a','b','3','2','C','D','E','F','G','H','I','J','K','f','g','h','i','P','Q','R','S','T','B','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','D','B','0','A','T','n','N','0','0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F','G','H','I','J','K','L','M','N','O','P','Q','R','S','T','U','V','W','X','Y','Z','a','b','g','h','i','j','k','l','m','C','G','2','3','b','a','Z','Y','h','g','J','I','H','G','F','E','D','C','C','G','2','3','b','a','Z','Y','h','g','J','I','H','G','F','E','D','C','C','G','2','3','b','a','Z','i','h','g','J','I','H','G','F','E','D','C','C','G','3','4','5','6','7','8','9','A','B','T','m','l','Y','Z','a','b','T','3','1','0','K','J','I','H','G','F','E','D','C','2','1','0','K','J','g','h','i','P','O','N','M','L','D','B','0','A','T','n','T','3','2','1','0','B','A','9','8','7','6','5','4','3','2','1','0','B','T','m','l','k','F','E','D','C','C','W','0','1','2','3','b','a','Z','Y','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','m','l','k','j','i','h','g','f','K','C','G','3','4','5','6','7','8','9','A','m','l','k','X','Y','Z','a','b','T','3','0','1','2','3','4','5','6','7','8','9','A','B','0','1','2','3','b','a','Z','Y','h','g','f','K','C','W','0','1','2','3','4','5','6','7','8','9','A','B','T','S','R','Q','P','O','N','M','L','U','V','W','X','Y','Z','i','h','g','f','K','T','5','3','2','1','0','B','A','9','8','7','6','5','4','3','2','1','0','B','A','m','l','Y','Z','a','b','C','W','0','1','2','3','b','a','Z','Y','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','m','l','k','j','i','h','g','J','K','C','G','2','3','b','a','Z','Y','h','g','J','I','H','G','F','E','D','C','C','G','2','3','b','a','Z','Y','h','g','J','I','H','G','F','E','D','C','C','G','2','3','b','a','Z','i','h','g','J','I','H','G','F','E','D','C','T','5','3','2','1','0','B','A','9','8','7','6','5','4','3','2','1','0','B','A','m','l','Y','Z','a','b','C','G','2','3','4','5','6','7','8','9','A','m','l','k','F','E','D','C','C','W','0','1','2','3','b','a','Z','Y','X','W','V','U','L','M','N','O','P','Q','R','S','T','B','A','9','8','7','6','i','h','g','f','K','C','G','2','3','4','5','6','i','h','g','J','I','H','G','F','E','D','C']
def raw0FastEnumeration : List (PartialState (Fin 38)) :=
  rawEnumerationWith rawPatch0 rawPatch0_positive raw0FastNeighbors raw0FastOracle
end FullTurnCertificate
