import FullTurnEfficientHints
import FullTurnRawCatalog
import GenericHopOracleSound
namespace FullTurnCertificate
open SimpleGraph
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def raw5EdgeValues : List (ℕ × ℕ) := [(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),(23,24),(24,25)]
theorem raw5_edge_values : rawPatch5.target.edges=raw5EdgeValues := by rfl
def raw5HopRows : Array (Array ℕ) := #[#[0,1,1,1,1,1,1,11,11,11,11,11,1,1,1,1,20,20,20,20,20,1,1,1,1,1],#[0,1,2,2,2,2,2,0,0,0,0,0,2,2,2,2,0,0,0,0,0,21,21,21,21,21],#[1,1,2,3,3,3,3,3,1,1,1,1,12,12,12,12,12,1,1,1,1,1,1,1,1,1],#[2,2,2,3,4,4,4,4,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4],#[3,3,3,3,4,5,5,5,5,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,5],#[4,4,4,4,4,5,6,6,6,6,6,4,4,4,4,4,4,4,4,4,4,4,4,6,6,6],#[5,5,5,5,5,5,6,7,7,7,7,7,5,5,5,5,5,5,5,5,5,5,7,7,7,7],#[8,6,6,6,6,6,6,7,8,8,8,8,6,6,6,6,6,8,8,8,8,25,25,25,25,25],#[9,9,7,7,7,7,7,7,8,9,9,9,7,7,7,7,9,9,9,9,9,7,7,7,7,7],#[10,10,10,8,8,8,8,8,8,9,10,10,10,10,10,10,10,10,10,10,10,10,8,8,8,8],#[11,11,11,11,9,9,9,9,9,9,10,11,11,11,11,11,11,11,11,11,11,11,11,9,9,9],#[0,0,0,0,0,0,10,10,10,10,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,10],#[2,2,2,2,2,2,2,2,2,2,2,2,12,13,13,13,13,13,2,2,2,2,2,2,2,2],#[12,12,12,12,12,12,12,12,12,12,12,12,12,13,14,14,14,14,14,12,12,12,12,12,12,12],#[13,13,13,13,13,13,13,13,13,13,13,13,13,13,14,15,15,15,15,15,13,13,13,13,13,13],#[14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,15,16,16,16,16,16,14,14,14,14,14],#[17,15,15,15,15,15,15,15,17,17,17,17,15,15,15,15,16,17,17,17,17,15,15,15,15,15],#[18,18,16,16,16,16,16,18,18,18,18,18,16,16,16,16,16,17,18,18,18,18,18,18,18,18],#[19,19,19,19,19,19,19,19,19,19,19,19,17,17,17,17,17,17,18,19,19,19,19,19,19,19],#[20,20,20,20,20,20,20,20,20,20,20,20,20,18,18,18,18,18,18,19,20,20,20,20,20,20],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,19,19,19,19,20,0,0,0,0,0],#[1,1,1,1,1,1,1,22,1,1,1,1,1,1,1,1,1,1,1,1,1,21,22,22,22,22],#[21,21,21,21,21,21,23,23,23,21,21,21,21,21,21,21,21,21,21,21,21,21,22,23,23,23],#[22,22,22,22,22,24,24,24,24,24,22,22,22,22,22,22,22,22,22,22,22,22,22,23,24,24],#[23,23,23,23,25,25,25,25,25,25,25,23,23,23,23,23,23,23,23,23,23,23,23,23,24,25],#[7,24,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,24,24,24,24,25]]
def raw5NeighborValues : Array ℕ := #[1,11,20,0,2,21,1,3,12,2,4,63,3,5,63,4,6,63,5,7,63,6,8,25,7,9,63,8,10,63,9,11,63,0,10,63,2,13,63,12,14,63,13,15,63,14,16,63,15,17,63,16,18,63,17,19,63,18,20,63,0,19,63,1,22,63,21,23,63,22,24,63,23,25,63,7,24,63]
def raw5FastNeighbors : Fin 26 → Finset (Fin 26) := hintedNeighbors raw5NeighborValues
def raw5FastOracle : Fin 26 → Fin 26 → Option (List (Fin 26)) :=
  hintOracle (rowHintHop raw5HopRows)
theorem raw5_fast_hop_entries : ∀u v : Fin 26,
    HopEntryAdjacent (natEdgeGraph 26 raw5EdgeValues) (rowHintHop raw5HopRows) u v := by
  decide +kernel

theorem raw5_fast_oracle_valid :
    OracleValid (natEdgeGraph rawPatch5.target.vertexCount rawPatch5.target.edges)
      raw5FastOracle := by
  change OracleValid (natEdgeGraph 26 rawPatch5.target.edges) (hintOracle (rowHintHop raw5HopRows))
  rw [raw5_edge_values]
  exact hintOracle_valid_of_adjacent_hops (rowHintHop raw5HopRows)
    (natEdgeGraph 26 raw5EdgeValues)
    (adjacent_hops_of_entries _ _ raw5_fast_hop_entries)

theorem raw5_fast_neighbors_valid :
    neighborHintsValid (natEdgeGraph rawPatch5.target.vertexCount rawPatch5.target.edges)
      raw5FastNeighbors := by
  change neighborHintsValid (natEdgeGraph 26 rawPatch5.target.edges) raw5FastNeighbors
  rw [raw5_edge_values]
  decide +kernel

#print axioms raw5_edge_values
#print axioms raw5_fast_hop_entries
#print axioms raw5_fast_oracle_valid
#print axioms raw5_fast_neighbors_valid
end FullTurnCertificate
