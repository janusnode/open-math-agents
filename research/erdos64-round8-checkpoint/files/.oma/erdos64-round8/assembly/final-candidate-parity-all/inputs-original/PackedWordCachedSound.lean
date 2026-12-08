import PackedWordLeaf
namespace FullTurnCertificate
theorem packedLeaf_sound_of_lookup {valid : RejectionWitness → Bool} {pool : List (List ℕ)}
    {targets : List NextTarget} {es : List (ℕ×ℕ)} {input rest : List ℕ}
    (hs : ∀index word w,sixWord pool index=some word → packedReject word=some w →
      valid w=true → WitnessValid es w)
    (h : packedLeaf valid pool targets es input=some rest) : LeafEvidence es targets := by
  cases input with
  | nil => simp [packedLeaf] at h
  | cons index ids =>
    cases hw : sixWord pool index with
    | none => simp [packedLeaf,hw] at h
    | some word =>
      by_cases hn : word%64=23
      · cases ht : targets[(word.shiftRight 6)%64]? with
        | none =>
          simp only [packedLeaf,hw,if_pos hn,ht] at h
          cases h
        | some target =>
          by_cases hv : word.shiftRight (6*(target.vertexCount+2))=63 ∧
              NextMapValid es target.vertexCount target.edges (unpackIds target.vertexCount 6 (word.shiftRight 12))
          · exact Or.inr ⟨(word.shiftRight 6)%64,target,_,ht,hv.2⟩
          · simp only [packedLeaf,hw,if_pos hn,ht,if_neg hv] at h
            cases h
      · cases hp : packedReject word with
        | none => simp [packedLeaf,hw,hn,hp] at h
        | some w =>
          by_cases hv : valid w=true
          · exact Or.inl ⟨w,hs index word w hw hp hv⟩
          · simp [packedLeaf,hw,hn,hp,hv] at h
end FullTurnCertificate
