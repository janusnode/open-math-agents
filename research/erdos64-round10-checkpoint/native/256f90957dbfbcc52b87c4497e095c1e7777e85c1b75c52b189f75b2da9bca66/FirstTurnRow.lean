import FirstTurnCheck
namespace ThetaThreeFirstTurn
open CoveredContact
def row : CertifiedRow 21 where
  edges := Meta.edges
  bounds := Meta.bounds
  center := Meta.center
  portP := Meta.portP
  portQ := Meta.portQ
  unused := Meta.unused
  adjP := Meta.adjP
  adjQ := Meta.adjQ
  adjUnused := Meta.adjUnused
  ports_ne := Meta.ports_ne
  unusedP := Meta.unusedP
  unusedQ := Meta.unusedQ
  S := Meta.S
  S_eq := Meta.S_eq
  faces := Meta.faces
  cover := Meta.cover
  face_miss := Meta.face_miss
  neighbors := Meta.neighbors
  neighbors_valid := Meta.neighbors_valid
  oracle := Meta.oracle
  oracle_valid := Meta.oracle_valid
  lengths := Meta.lengths
  lengths_valid := Meta.lengths_valid
  targets := Targets.targets
  input := Check.input
  checked := Check.checked
#print axioms row
end ThetaThreeFirstTurn
