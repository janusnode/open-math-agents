import RowTargets
import RemainingLeafCertificatesStandalone
import NoCopiesClosure

namespace MissingSeedClosure
open SimpleGraph Function OddContact OldOrFresh ThetaFiveMissing
open RowTargets

structure Context {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  avoid : AvoidsBadWitnesses G
  matching : ThetaThreeMatching.HasMate G
  degree : ∀ v, G.degree v = 3
  transitive : ∀ x y, ∃ g : G ≃g G, g x = y
  missing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
    ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w

theorem terminal26_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target26 := by
  rintro ⟨f⟩
  rcases RemainingLeafCertificates.Leaf090.outcome G f ctx.degree ctx.transitive with h | h | h
  · exact ctx.avoid.no16 h
  · exact ctx.avoid.no32 h
  · exact ctx.missing h

theorem terminal27_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target27 := by
  rintro ⟨f⟩
  rcases RemainingLeafCertificates.Leaf094.outcome G f ctx.degree ctx.transitive with h | h | h
  · exact ctx.avoid.no16 h
  · exact ctx.avoid.no32 h
  · exact ctx.missing h

theorem terminal28_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target28 := by
  rintro ⟨f⟩
  rcases RemainingLeafCertificates.Leaf127.outcome G f ctx.degree ctx.transitive with h | h | h
  · exact ctx.avoid.no16 h
  · exact ctx.avoid.no32 h
  · exact ctx.missing h

def ClosedList {V : Type*} (G : SimpleGraph V) (L : List NextTarget) : Prop :=
  ∀ target ∈ L, NoTargetCopy G target

theorem closedList_nil {V : Type*} {G : SimpleGraph V} : ClosedList G [] := by
  intro target ht
  cases ht

theorem closedList_cons {V : Type*} {G : SimpleGraph V} {t : NextTarget} {L : List NextTarget}
    (ht : NoTargetCopy G t) (hL : ClosedList G L) : ClosedList G (t::L) := by
  intro target hm
  rcases List.mem_cons.mp hm with he | he
  · subst target
    exact ht
  · exact hL target he

theorem close_from_next_suffix {V : Type*} {G : SimpleGraph V}
    (source : NextTarget) (L : List NextTarget)
    (next : ∀ _f : (OddContact.natEdgeGraph source.vertexCount source.edges).Copy G,
      ∃ (index : ℕ) (target : NextTarget), L[index]? = some target ∧
        (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G)
    (closed : ClosedList G L) : NoTargetCopy G source := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := next f
  exact closed target (List.mem_of_getElem? ht) hcopy

theorem terminal_suffix_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : ClosedList G (targets.drop 26) := by
  change ClosedList G [target26,target27,target28]
  exact closedList_cons (terminal26_closed ctx)
    (closedList_cons (terminal27_closed ctx) (closedList_cons (terminal28_closed ctx) closedList_nil))

#print axioms terminal26_closed
#print axioms terminal27_closed
#print axioms terminal28_closed
#print axioms terminal_suffix_closed
end MissingSeedClosure
