import PooledSixCore
namespace FullTurnCertificate
def packedReject (word : ℕ) : Option RejectionWitness :=
  let tag := word%64
  let n := (word.shiftRight 6)%64
  if tag=13 then
    if word.shiftRight 36=63 then
      some (.degreeFour n (unpackIds 4 6 (word.shiftRight 12))) else none
  else if tag=28 ∨ tag=24 ∨ tag=12 then
    if word.shiftRight (6*(n+2))=63 then
      let c := unpackIds n 6 (word.shiftRight 12)
      if tag=28 then some (.shortCycle c)
      else if tag=24 then some (.oddCycle c)
      else if n=16 then some (.cycle16 c)
      else if n=32 then some (.cycle32 c) else none
    else none
  else if tag=29 then
    if word.shiftRight 156=63 then
      some (.theta n (unpackIds 12 6 (word.shiftRight 12))
        (unpackIds 12 6 (word.shiftRight 84))) else none
  else none
def packedLeaf (valid : RejectionWitness → Bool) (pool : List (List ℕ))
    (targets : List NextTarget) (es : List (ℕ×ℕ)) : List ℕ → Option (List ℕ)
  | [] => none
  | index::ids =>
    match sixWord pool index with
    | none => none
    | some word =>
      if word%64=23 then
        let next := (word.shiftRight 6)%64
        match targets[next]? with
        | none => none
        | some target =>
          let codes := unpackIds target.vertexCount 6 (word.shiftRight 12)
          if word.shiftRight (6*(target.vertexCount+2))=63 ∧
              NextMapValid es target.vertexCount target.edges codes then some ids else none
      else
        match packedReject word with
        | none => none
        | some w => if valid w=true then some ids else none
theorem packedLeaf_sound {valid : RejectionWitness → Bool} {pool : List (List ℕ)}
    {targets : List NextTarget} {es : List (ℕ×ℕ)} {input rest : List ℕ}
    (hs : ∀w,valid w=true → WitnessValid es w)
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
          · exact Or.inl ⟨w,hs w hv⟩
          · simp [packedLeaf,hw,hn,hp,hv] at h
#print axioms packedLeaf_sound
end FullTurnCertificate
