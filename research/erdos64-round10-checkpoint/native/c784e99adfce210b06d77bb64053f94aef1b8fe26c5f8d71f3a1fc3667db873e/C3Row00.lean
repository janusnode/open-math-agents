import C3Check00
namespace C3Row00
open CoveredContact
open C3Meta00
def row : CertifiedRow 30 where
  edges := C3Meta00.edges
  bounds := C3Meta00.bounds
  center := C3Meta00.center
  portP := C3Meta00.portP
  portQ := C3Meta00.portQ
  unused := C3Meta00.unused
  adjP := C3Meta00.adjP
  adjQ := C3Meta00.adjQ
  adjUnused := C3Meta00.adjUnused
  ports_ne := C3Meta00.ports_ne
  unusedP := C3Meta00.unusedP
  unusedQ := C3Meta00.unusedQ
  S := C3Meta00.S
  S_eq := C3Meta00.S_eq
  faces := C3Meta00.faces
  cover := C3Meta00.cover
  face_miss := C3Meta00.face_miss
  neighbors := C3Meta00.neighbors
  neighbors_valid := C3Meta00.neighbors_valid
  oracle := C3Meta00.oracle
  oracle_valid := C3Meta00.oracle_valid
  lengths := C3Meta00.lengths
  lengths_valid := C3Meta00.lengths_valid
  targets := C3Check00.targets
  input := C3Check00.input
  checked := C3Check00.checked
#print axioms row
end C3Row00
