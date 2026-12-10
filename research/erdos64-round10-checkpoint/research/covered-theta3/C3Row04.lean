import C3Check04
namespace C3Row04
open CoveredContact
open C3Meta04
def row : CertifiedRow 35 where
  edges := C3Meta04.edges
  bounds := C3Meta04.bounds
  center := C3Meta04.center
  portP := C3Meta04.portP
  portQ := C3Meta04.portQ
  unused := C3Meta04.unused
  adjP := C3Meta04.adjP
  adjQ := C3Meta04.adjQ
  adjUnused := C3Meta04.adjUnused
  ports_ne := C3Meta04.ports_ne
  unusedP := C3Meta04.unusedP
  unusedQ := C3Meta04.unusedQ
  S := C3Meta04.S
  S_eq := C3Meta04.S_eq
  faces := C3Meta04.faces
  cover := C3Meta04.cover
  face_miss := C3Meta04.face_miss
  neighbors := C3Meta04.neighbors
  neighbors_valid := C3Meta04.neighbors_valid
  oracle := C3Meta04.oracle
  oracle_valid := C3Meta04.oracle_valid
  lengths := C3Meta04.lengths
  lengths_valid := C3Meta04.lengths_valid
  targets := C3Check04.targets
  input := C3Check04.input
  checked := C3Check04.checked
#print axioms row
end C3Row04
