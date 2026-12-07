import FullTurnNextPatch

/-! A positive leaf parser. N carries a catalogue index and exactly one Nat
label per target vertex. The checker proves an actual next-patch embedding;
no equality of graph spectra, isomorphism hash, or search claim is trusted. -/

namespace FullTurnCertificate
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

#print axioms next_valid_of_checked_parsed
#print axioms checked_next_exists
#print axioms target_copy_of_checked_next
end FullTurnCertificate
