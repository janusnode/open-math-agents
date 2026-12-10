import C3Check07
namespace C3Row07
open CoveredContact
open C3Meta07
def row : CertifiedRow 40 where
  edges := C3Meta07.edges
  bounds := C3Meta07.bounds
  center := C3Meta07.center
  portP := C3Meta07.portP
  portQ := C3Meta07.portQ
  unused := C3Meta07.unused
  adjP := C3Meta07.adjP
  adjQ := C3Meta07.adjQ
  adjUnused := C3Meta07.adjUnused
  ports_ne := C3Meta07.ports_ne
  unusedP := C3Meta07.unusedP
  unusedQ := C3Meta07.unusedQ
  S := C3Meta07.S
  S_eq := C3Meta07.S_eq
  faces := C3Meta07.faces
  cover := C3Meta07.cover
  face_miss := C3Meta07.face_miss
  neighbors := C3Meta07.neighbors
  neighbors_valid := C3Meta07.neighbors_valid
  oracle := C3Meta07.oracle
  oracle_valid := C3Meta07.oracle_valid
  lengths := C3Meta07.lengths
  lengths_valid := C3Meta07.lengths_valid
  targets := C3Check07.targets
  input := C3Check07.input
  checked := C3Check07.checked
#print axioms row
end C3Row07
