import OddNextParser

namespace OddContact
open SimpleGraph Function

/-- A finite equality certificate: the newly inserted cycle has one of the
known code supports. Actual-G freshness supplies the contradiction callback. -/
def KnownCodeSupport (known : List (List ℕ)) (labels : Fin 12 → ℕ) : Prop :=
  ∃ (index : ℕ) (c : List ℕ), known[index]? = some c ∧ Finset.univ.image labels = c.toFinset

theorem KnownCodeSupport.exists_mem {known : List (List ℕ)} {labels : Fin 12 → ℕ}
    (h : KnownCodeSupport known labels) :
    ∃ c ∈ known, Finset.univ.image labels = c.toFinset := by
  obtain ⟨index,c,hc,hs⟩ := h
  exact ⟨c,List.mem_of_getElem? hc,hs⟩

def parseSameSupport : List Char → Option (ℕ × List Char)
  | [] => none
  | tag::input => if tag = 'K' then readDigit input else none

def checkSameSupport (known : List (List ℕ)) (labels : Fin 12 → ℕ)
    (input : List Char) : Option (List Char) := do
  let (index,rest) ← parseSameSupport input
  let c ← known[index]?
  if Finset.univ.image labels = c.toFinset then pure rest else none

theorem knownCodeSupport_of_checked {known : List (List ℕ)} {labels : Fin 12 → ℕ}
    {input rest : List Char} (hc : checkSameSupport known labels input = some rest) :
    KnownCodeSupport known labels := by
  cases hp : parseSameSupport input with
  | none => simp [checkSameSupport,hp] at hc
  | some pair =>
    rcases pair with ⟨index,tail⟩
    cases ht : known[index]? with
    | none => simp [checkSameSupport,hp,ht] at hc
    | some c =>
      by_cases hv : Finset.univ.image labels = c.toFinset
      · exact ⟨index,c,ht,hv⟩
      · simp [checkSameSupport,hp,ht,hv] at hc

def LeafEvidence (es : List (ℕ × ℕ)) (targets : List NextTarget)
    (sameSupport : Prop := False) : Prop :=
  sameSupport ∨ (∃ w : RejectionWitness, WitnessValid es w) ∨
    ∃ (index : ℕ) (target : NextTarget) (codes : List ℕ),
      targets[index]? = some target ∧ NextMapValid es target.vertexCount target.edges codes

def checkLeaf (targets : List NextTarget) (es : List (ℕ × ℕ))
    (known : List (List ℕ)) (labels : Fin 12 → ℕ) (input : List Char) : Option (List Char) :=
  match checkSameSupport known labels input with
  | some rest => some rest
  | none => match checkWitness es input with
    | some rest => some rest
    | none => match checkNext targets es input with
      | none => none
      | some (_,rest) => some rest

theorem leafEvidence_of_checked {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {known : List (List ℕ)} {labels : Fin 12 → ℕ} {input rest : List Char}
    (h : checkLeaf targets es known labels input = some rest) :
    LeafEvidence es targets (KnownCodeSupport known labels) := by
  cases hs : checkSameSupport known labels input with
  | some tail => exact Or.inl (knownCodeSupport_of_checked hs)
  | none =>
    cases hw : checkWitness es input with
    | some tail =>
      obtain ⟨w,_,hv⟩ := checked_witness_exists hw
      exact Or.inr (Or.inl ⟨w,hv⟩)
    | none =>
      cases hn : checkNext targets es input with
      | none => simp [checkLeaf,hs,hw,hn] at h
      | some pair =>
        rcases pair with ⟨index,tail⟩
        obtain ⟨target,codes,ht,_,hv⟩ := checked_next_exists hn
        exact Or.inr (Or.inr ⟨index,target,codes,ht,hv⟩)

theorem next_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    {sameSupport : Prop} (R : EdgeRealization es G) (avoid : AvoidsBadWitnesses G)
    (hsame : sameSupport → False) (h : LeafEvidence es targets sameSupport) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]? = some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  rcases h with hs | ⟨w,hw⟩ | ⟨index,target,codes,ht,hv⟩
  · exact False.elim (hsame hs)
  · exact False.elim (false_of_valid_witness R.labels R.injective R.adjacent avoid hw)
  · exact ⟨index,target,ht,⟨nextPatchCopy R.labels R.injective R.adjacent hv⟩⟩

def ClosesTargets {V : Type*} (G : SimpleGraph V) (targets : List NextTarget) : Prop :=
  ∀ (index : ℕ) (target : NextTarget), targets[index]? = some target →
    ¬(natEdgeGraph target.vertexCount target.edges) ⊑ G

theorem false_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    {sameSupport : Prop} (R : EdgeRealization es G) (avoid : AvoidsBadWitnesses G)
    (hsame : sameSupport → False) (hnext : ClosesTargets G targets)
    (h : LeafEvidence es targets sameSupport) : False := by
  obtain ⟨index,target,ht,hcopy⟩ := next_of_leafEvidence R avoid hsame h
  exact hnext index target ht hcopy

#print axioms knownCodeSupport_of_checked
#print axioms leafEvidence_of_checked
#print axioms next_of_leafEvidence
#print axioms false_of_leafEvidence
end OddContact
