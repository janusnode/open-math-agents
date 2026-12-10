import RowTargets
import NoCopiesClosure
/-! Janus round9 closure interfaces without unused terminal certificates. -/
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

def RawClosed {V : Type*} (G : SimpleGraph V) (models : List (ℕ × List (ℕ × ℕ))) : Prop :=
  ∀ m ∈ models, ¬Nonempty ((OddContact.natEdgeGraph m.1 m.2).Copy G)

theorem rawClosed_map_iff {V : Type*} (G : SimpleGraph V) (models : List NextTarget) :
    RawClosed G (models.map (fun t => (t.vertexCount,t.edges))) ↔ ClosedList G models := by
  constructor
  · intro h t ht
    exact h (t.vertexCount,t.edges) (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · intro h m hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact h t ht

#print axioms rawClosed_map_iff
end MissingSeedClosure
