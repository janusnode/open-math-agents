import C3Terminal06
namespace C3Evidence06
open CoveredContact C3Split06
open C3Meta06

theorem evidence : EnumerationEvidence targets edges prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  intro node hm
  have h := C3Terminal06.evidence node hm
  rcases h with hw | ht | ⟨index,target,codes,hi,_⟩
  · exact Or.inl hw
  · exact Or.inr (Or.inl ht)
  · simp at hi

def row : CertifiedEvidenceRow 42 where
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
  targets := C3Split06.targets
  evidence := evidence
#print axioms evidence
#print axioms row
end C3Evidence06
