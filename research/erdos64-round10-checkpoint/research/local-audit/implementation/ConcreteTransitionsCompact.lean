import TerminalClosuresCompact
import Prefix12ActualTransitionFast
import DegreeTwoOldCases
import RowInstance01
import RowInstance02
import RowInstance03
import RowInstance04
import RowInstance05
import RowInstance06
import RowInstance07
import RowInstance08
import RowInstance09
import RowInstance10
import RowInstance11
import RowInstance12
import RowInstance13
import RowInstance14
import RowInstance15
import RowInstance16
import RowInstance17
import RowInstance18
import RowInstance19
import RowInstance20
import RowInstance21
import RowInstance22
import RowInstance23
import RowInstance24
import RowInstance25

namespace MissingSeedClosure
open SimpleGraph OddContact OldOrFresh ThetaFiveMissing
open RowTargets

theorem next_target0 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target0.vertexCount target0.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 1)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact OddContact.Prefix12ActualFast.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target0

theorem next_target1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target1.vertexCount target1.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 2)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance01.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target1

theorem next_target2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target2.vertexCount target2.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 3)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance02.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target2

theorem next_target3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target3.vertexCount target3.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 4)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance03.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target3

theorem next_target4 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target4.vertexCount target4.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 5)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance04.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target4

theorem next_target5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target5.vertexCount target5.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 6)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance05.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target5

theorem next_target6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target6.vertexCount target6.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 7)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance06.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target6

theorem next_target7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target7.vertexCount target7.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 8)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance07.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target7

theorem next_target8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target8.vertexCount target8.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 9)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance08.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target8

theorem next_target9 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target9.vertexCount target9.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 10)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance09.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target9

theorem next_target10 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target10.vertexCount target10.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 11)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨g⟩ := OldOrFresh.DegreeTwoCase.fresh_star_of_seed_copy G ctx.degree ctx.avoid f
  exact RowInstance10.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive g
#print axioms next_target10

theorem next_target11 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target11.vertexCount target11.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 12)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance11.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target11

theorem next_target12 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target12.vertexCount target12.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 13)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance12.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target12

theorem next_target13 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target13.vertexCount target13.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 14)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance13.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target13

theorem next_target14 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target14.vertexCount target14.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 15)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance14.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target14

theorem next_target15 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target15.vertexCount target15.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 16)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance15.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target15

theorem next_target16 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target16.vertexCount target16.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 17)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance16.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target16

theorem next_target17 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target17.vertexCount target17.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 18)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance17.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target17

theorem next_target18 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target18.vertexCount target18.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 19)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance18.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target18

theorem next_target19 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target19.vertexCount target19.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 20)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance19.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target19

theorem next_target20 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target20.vertexCount target20.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 21)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance20.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target20

theorem next_target21 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target21.vertexCount target21.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 22)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance21.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target21

theorem next_target22 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target22.vertexCount target22.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 23)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance22.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target22

theorem next_target23 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target23.vertexCount target23.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 24)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance23.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target23

theorem next_target24 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target24.vertexCount target24.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 25)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance24.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target24

theorem next_target25 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G)
    (f : (OddContact.natEdgeGraph target25.vertexCount target25.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (targets.drop 26)[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact RowInstance25.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f
#print axioms next_target25

end MissingSeedClosure
