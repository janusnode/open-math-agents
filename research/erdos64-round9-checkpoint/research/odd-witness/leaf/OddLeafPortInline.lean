import OddSupportSemantics
import OddFilteredEnumeration
/-! Checked Janus R8/R9 leaf semantics and predicate fold; no theta3/5 rejection. -/

/- Source: OddBasicWitnessParser.lean -/
/- Ported checked Janus R8 basic parser; theta3/5 rejection constructors omitted. -/
namespace OddContact
open SimpleGraph Function
inductive RejectionWitness where
  | degreeFour (center : ℕ) (neighbors : List ℕ)
  | shortCycle (cycle : List ℕ)
  | oddCycle (cycle : List ℕ)
  | cycle16 (cycle : List ℕ)
  | cycle32 (cycle : List ℕ)
  deriving DecidableEq, Repr
def WitnessValid (es : List (ℕ × ℕ)) : RejectionWitness → Prop
  | .degreeFour center neighbors => DegreeFourValid es center neighbors
  | .shortCycle c => CycleValid es (c.length-3) c ∧ c.length < 12
  | .oddCycle c => CycleValid es (c.length-3) c ∧ Odd c.length
  | .cycle16 c => CycleValid es 13 c
  | .cycle32 c => CycleValid es 29 c
instance (es : List (ℕ × ℕ)) (w : RejectionWitness) : Decidable (WitnessValid es w) := by
  cases w <;> unfold WitnessValid <;> infer_instance
structure AvoidsBadWitnesses {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop where
  degree : ∀ v, G.degree v ≤ 3
  girth : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length
  bipartite : G.IsBipartite
  no16 : ¬ cycleGraph 16 ⊑ G
  no32 : ¬ cycleGraph 32 ⊑ G
theorem false_of_valid_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    (avoid : AvoidsBadWitnesses G) {w : RejectionWitness} (h : WitnessValid es w) : False := by
  cases w with
  | degreeFour center neighbors =>
    exact false_of_degree_four F hF hadj h avoid.degree
  | shortCycle c =>
    have hL := h.1.1
    have hshort : c.length < 12 := h.2
    exact false_of_short_cycle F hF hadj h.1 (by omega) avoid.girth
  | oddCycle c =>
    have hL := h.1.1
    exact false_of_odd_cycle F hF hadj h.1 (by simpa only [← hL] using h.2) avoid.bipartite
  | cycle16 c => exact avoid.no16 (contains16_of_valid F hF hadj h)
  | cycle32 c => exact avoid.no32 (contains32_of_valid F hF hadj h)
def decodeDigit (c : Char) : Option ℕ :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n-65+10)
  else if 97 ≤ n ∧ n ≤ 122 then some (n-97+36)
  else if n=45 then some 62
  else if n=95 then some 63
  else none
def readDigit : List Char → Option (ℕ × List Char)
  | [] => none
  | c::cs => do
      let n ← decodeDigit c
      pure (n,cs)
def readDigits : ℕ → List Char → Option (List ℕ × List Char)
  | 0, cs => some ([],cs)
  | n+1, cs => do
      let (v,tail) ← readDigit cs
      let (vs,rest) ← readDigits n tail
      pure (v::vs,rest)
def parseWitness : List Char → Option (RejectionWitness × List Char)
  | [] => none
  | tag::input =>
    if tag='D' then do
      let (v,tail) ← readDigit input
      let (neighbors,rest) ← readDigits 4 tail
      pure (.degreeFour v neighbors,rest)
    else if tag='S' ∨ tag='O' ∨ tag='C' then do
      let (n,tail) ← readDigit input
      let (c,rest) ← readDigits n tail
      if tag='S' then pure (.shortCycle c,rest)
      else if tag='O' then pure (.oddCycle c,rest)
      else if n=16 then pure (.cycle16 c,rest)
      else if n=32 then pure (.cycle32 c,rest)
      else none
    else none
def checkWitness (es : List (ℕ × ℕ)) (input : List Char) : Option (List Char) := do
  let (w,rest) ← parseWitness input
  if WitnessValid es w then pure rest else none
theorem valid_of_checked_parsed {es : List (ℕ × ℕ)} {input rest : List Char}
    {w : RejectionWitness} (hp : parseWitness input = some (w,rest))
    (hc : checkWitness es input = some rest) : WitnessValid es w := by
  by_contra hn
  simp [checkWitness,hp,hn] at hc
theorem checked_witness_exists {es : List (ℕ × ℕ)} {input rest : List Char}
    (hc : checkWitness es input = some rest) :
    ∃ w, parseWitness input = some (w,rest) ∧ WitnessValid es w := by
  cases hp : parseWitness input with
  | none => simp [checkWitness,hp] at hc
  | some pair =>
    rcases pair with ⟨w,tail⟩
    by_cases hv : WitnessValid es w
    · have he : tail=rest := by simpa [checkWitness,hp,hv] using hc
      subst tail
      exact ⟨w,rfl,hv⟩
    · simp [checkWitness,hp,hv] at hc
theorem false_of_checked_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    (avoid : AvoidsBadWitnesses G) {input rest : List Char}
    (hc : checkWitness es input = some rest) : False := by
  obtain ⟨w,_,hw⟩ := checked_witness_exists hc
  exact false_of_valid_witness F hF hadj avoid hw
end OddContact

/- Source: OddNextParser.lean -/
namespace OddContact
open SimpleGraph
structure NextTarget where
  vertexCount : ℕ
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr
def parseNext (targets : List NextTarget) :
    List Char → Option (ℕ × List ℕ × List Char)
  | [] => none
  | tag::input =>
    if tag='N' then do
      let (index,tail) ← readDigit input
      let target ← targets[index]?
      let (codes,rest) ← readDigits target.vertexCount tail
      pure (index,codes,rest)
    else none
def checkNext (targets : List NextTarget) (es : List (ℕ × ℕ))
    (input : List Char) : Option (ℕ × List Char) := do
  let (index,codes,rest) ← parseNext targets input
  let target ← targets[index]?
  if NextMapValid es target.vertexCount target.edges codes then
    pure (index,rest) else none
theorem next_valid_of_checked_parsed {targets : List NextTarget}
    {es : List (ℕ × ℕ)} {input rest : List Char} {index : ℕ}
    {target : NextTarget} {codes : List ℕ}
    (hp : parseNext targets input = some (index,codes,rest))
    (ht : targets[index]? = some target)
    (hc : checkNext targets es input = some (index,rest)) :
    NextMapValid es target.vertexCount target.edges codes := by
  by_contra hn
  simp [checkNext,hp,ht,hn] at hc
theorem checked_next_exists {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {input rest : List Char} {index : ℕ}
    (hc : checkNext targets es input = some (index,rest)) :
    ∃ target codes,
      targets[index]? = some target ∧
      parseNext targets input = some (index,codes,rest) ∧
      NextMapValid es target.vertexCount target.edges codes := by
  cases hp : parseNext targets input with
  | none => simp [checkNext,hp] at hc
  | some triple =>
    rcases triple with ⟨next,codes,tail⟩
    cases ht : targets[next]? with
    | none => simp [checkNext,hp,ht] at hc
    | some target =>
      by_cases hv : NextMapValid es target.vertexCount target.edges codes
      · have he : (next,tail)=(index,rest) := by simpa [checkNext,hp,ht,hv] using hc
        have hi : next=index := congrArg Prod.fst he
        have hr : tail=rest := congrArg Prod.snd he
        subst next
        subst tail
        exact ⟨target,codes,ht,rfl,hv⟩
      · simp [checkNext,hp,ht,hv] at hc
theorem target_copy_of_checked_next {V : Type*} {G : SimpleGraph V}
    {targets : List NextTarget} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {input rest : List Char} {index : ℕ} {target : NextTarget}
    (ht : targets[index]? = some target)
    (hc : checkNext targets es input = some (index,rest)) :
    Nonempty ((natEdgeGraph target.vertexCount target.edges).Copy G) := by
  obtain ⟨t,codes,hT,_,hv⟩ := checked_next_exists hc
  have he : t=target := Option.some.inj (hT.symm.trans ht)
  subst t
  exact ⟨nextPatchCopy F hF hadj hv⟩
end OddContact

/- Source: OddLeafEvidence.lean -/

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

/- Source: OddFoldChecker.lean -/

/-! Checked Janus R8 fold, generalized to an arbitrary leaf predicate and
adapted to the complete odd-overlap/phase-filtered enumeration. -/
namespace OddContact

def foldStates {σ α : Type*} (leaf : σ → α → Option α) : List σ → α → Option α
  | [],input => some input
  | state::states,input => do
      let rest ← leaf state input
      foldStates leaf states rest

theorem foldStates_append {σ α : Type*} (leaf : σ → α → Option α)
    (xs ys : List σ) (input : α) :
    foldStates leaf (xs++ys) input =
      (foldStates leaf xs input).bind (foldStates leaf ys) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,foldStates]
    cases h : leaf x input <;> simp [ih]

theorem foldStates_flatMap {σ α β : Type*} (leaf : σ → α → Option α)
    (xs : List β) (f : β → List σ) (input : α) :
    foldStates leaf (xs.flatMap f) input =
      xs.foldlM (fun tail x => foldStates leaf (f x) tail) input := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,foldStates_append,List.foldlM_cons]
    cases h : foldStates leaf (f x) input <;> simp [ih]

theorem evidence_of_foldStates_mem {σ α : Type*} {leaf : σ → α → Option α}
    {Evidence : σ → Prop}
    (hleaf : ∀ state input rest, leaf state input = some rest → Evidence state)
    {states : List σ} {input rest : α} (h : foldStates leaf states input = some rest)
    {state : σ} (hm : state ∈ states) : Evidence state := by
  induction states generalizing input with
  | nil => simp at hm
  | cons first states ih =>
    cases hl : leaf first input with
    | none => simp [foldStates,hl] at h
    | some tail =>
      have hs : foldStates leaf states tail = some rest := by simpa [foldStates,hl] using h
      rcases List.mem_cons.mp hm with he | hm
      · subst state
        exact hleaf first input tail hl
      · exact ih hs hm

def foldFilteredEnumeration {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => ((candidatePatterns A m).filter (allow A)).foldlM (fun tail p =>
      let a := patternAssignment A p
      if Compatible S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldFilteredEnumeration leaf allow prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldFilteredEnumeration_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldStates leaf (enumerateFilteredStates allow prune S m faces) input =
      foldFilteredEnumeration leaf allow prune S m faces input := by
  induction faces generalizing S m input with
  | nil =>
    simp only [enumerateFilteredStates,foldFilteredEnumeration]
    cases prune (S,m) <;> simp [foldStates]
  | cons A rest ih =>
    simp only [enumerateFilteredStates,foldFilteredEnumeration,foldStates_flatMap]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc,foldStates]

theorem evidence_of_foldFilteredEnumeration_mem {n : ℕ} {α : Type*}
    {leaf : PartialState (Fin n) → α → Option α} {Evidence : PartialState (Fin n) → Prop}
    (hleaf : ∀ state input rest, leaf state input = some rest → Evidence state)
    {allow : (Fin 12 → Fin n) → OverlapPattern → Bool}
    {prune : PartialState (Fin n) → Bool} {S : Finset (Fin n)}
    {m : Fin 12 → Option (Fin n)} {faces : List (Fin 12 → Fin n)} {input rest : α}
    (h : foldFilteredEnumeration leaf allow prune S m faces input = some rest)
    {state : PartialState (Fin n)}
    (hm : state ∈ enumerateFilteredStates allow prune S m faces) : Evidence state := by
  have hstates : foldStates leaf (enumerateFilteredStates allow prune S m faces) input = some rest := by
    rwa [foldFilteredEnumeration_eq]
  exact evidence_of_foldStates_mem hleaf hstates hm

def checkEnumeration {n : ℕ} (targets : List NextTarget) (edges : List (ℕ × ℕ))
    (known : List (List ℕ))
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n))
    (input : List Char) : Option (List Char) :=
  foldFilteredEnumeration
    (fun state => checkLeaf targets (extensionEdges edges (cycleLabel state.2)) known (cycleLabel state.2))
    allow prune S m faces input

/-- Ground row certificates require exactly an empty unconsumed tail. -/
theorem leafEvidence_of_exact_enumeration_mem {n : ℕ}
    {targets : List NextTarget} {edges : List (ℕ × ℕ)} {known : List (List ℕ)}
    {allow : (Fin 12 → Fin n) → OverlapPattern → Bool}
    {prune : PartialState (Fin n) → Bool} {S : Finset (Fin n)}
    {m : Fin 12 → Option (Fin n)} {faces : List (Fin 12 → Fin n)} {input : List Char}
    (h : checkEnumeration targets edges known allow prune S m faces input = some [])
    {state : PartialState (Fin n)}
    (hm : state ∈ enumerateFilteredStates allow prune S m faces) :
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets
      (KnownCodeSupport known (cycleLabel state.2)) := by
  exact evidence_of_foldFilteredEnumeration_mem
    (fun _ _ _ hc => leafEvidence_of_checked hc) h hm

#print axioms evidence_of_foldStates_mem
#print axioms foldFilteredEnumeration_eq
#print axioms evidence_of_foldFilteredEnumeration_mem
end OddContact
