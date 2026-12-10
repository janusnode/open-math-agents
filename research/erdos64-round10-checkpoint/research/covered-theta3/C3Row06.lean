import C3Check06
namespace C3Row06
open CoveredContact
open C3Meta06
def row : CertifiedRow 42 where
  edges := C3Meta06.edges
  bounds := C3Meta06.bounds
  center := C3Meta06.center
  portP := C3Meta06.portP
  portQ := C3Meta06.portQ
  unused := C3Meta06.unused
  adjP := C3Meta06.adjP
  adjQ := C3Meta06.adjQ
  adjUnused := C3Meta06.adjUnused
  ports_ne := C3Meta06.ports_ne
  unusedP := C3Meta06.unusedP
  unusedQ := C3Meta06.unusedQ
  S := C3Meta06.S
  S_eq := C3Meta06.S_eq
  faces := C3Meta06.faces
  cover := C3Meta06.cover
  face_miss := C3Meta06.face_miss
  neighbors := C3Meta06.neighbors
  neighbors_valid := C3Meta06.neighbors_valid
  oracle := C3Meta06.oracle
  oracle_valid := C3Meta06.oracle_valid
  lengths := C3Meta06.lengths
  lengths_valid := C3Meta06.lengths_valid
  targets := C3Check06.targets
  input := C3Check06.input
  checked := C3Check06.checked
#print axioms row
end C3Row06
