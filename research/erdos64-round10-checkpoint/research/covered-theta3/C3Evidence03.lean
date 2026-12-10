import C3Terminal03
namespace C3Evidence03
open CoveredContact C3Split03
open C3Meta03

theorem evidence : EnumerationEvidence targets edges prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  intro node hm
  have h := C3Terminal03.evidence node hm
  rcases h with hw | ht | ⟨index,target,codes,hi,_⟩
  · exact Or.inl hw
  · exact Or.inr (Or.inl ht)
  · simp at hi

def row : CertifiedEvidenceRow 36 where
  edges := C3Meta03.edges
  bounds := C3Meta03.bounds
  center := C3Meta03.center
  portP := C3Meta03.portP
  portQ := C3Meta03.portQ
  unused := C3Meta03.unused
  adjP := C3Meta03.adjP
  adjQ := C3Meta03.adjQ
  adjUnused := C3Meta03.adjUnused
  ports_ne := C3Meta03.ports_ne
  unusedP := C3Meta03.unusedP
  unusedQ := C3Meta03.unusedQ
  S := C3Meta03.S
  S_eq := C3Meta03.S_eq
  faces := C3Meta03.faces
  cover := C3Meta03.cover
  face_miss := C3Meta03.face_miss
  neighbors := C3Meta03.neighbors
  neighbors_valid := C3Meta03.neighbors_valid
  oracle := C3Meta03.oracle
  oracle_valid := C3Meta03.oracle_valid
  lengths := C3Meta03.lengths
  lengths_valid := C3Meta03.lengths_valid
  targets := C3Split03.targets
  evidence := evidence
#print axioms evidence
#print axioms row
end C3Evidence03
