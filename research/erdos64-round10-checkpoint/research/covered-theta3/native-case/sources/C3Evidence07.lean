import C3Terminal07
namespace C3Evidence07
open CoveredContact C3Split07
open C3Meta07

theorem evidence : EnumerationEvidence targets edges prune S
    (rootContact portP center portQ) (CoveredContact.faceFunctions faces) := by
  intro node hm
  have h := C3Terminal07.evidence node hm
  rcases h with hw | ht | ⟨index,target,codes,hi,_⟩
  · exact Or.inl hw
  · exact Or.inr (Or.inl ht)
  · simp at hi

def row : CertifiedEvidenceRow 40 where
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
  targets := C3Split07.targets
  evidence := evidence
#print axioms evidence
#print axioms row
end C3Evidence07
