import StageH3Common
import RawSeed1Target
import TerminalTurnCertificates
import DegreeTwoOldCases
import Seed1Instance01
import Seed1Instance07
import Seed1Instance08
import Seed1Instance09
import Seed1Instance10
import Seed1Instance18
import Seed1Instance19
import Seed1Instance20
import Seed1Instance21

namespace R10Seed1
open SimpleGraph Function OddContact

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem closed26 (ctx : StageH3.Context G) : StageH3.NoTargetCopy G target26 := by
  rintro ⟨f⟩
  rcases ThetaFiveMissing.RemainingLeafCertificates.Leaf090.outcome G f ctx.degree ctx.transitive with h | h | h
  · exact ctx.avoid.no16 h
  · exact ctx.avoid.no32 h
  · exact ctx.missing h

theorem closed28 (ctx : StageH3.Context G) : StageH3.NoTargetCopy G target28 := by
  rintro ⟨f⟩
  rcases ThetaFiveMissing.RemainingLeafCertificates.Leaf127.outcome G f ctx.degree ctx.transitive with h | h | h
  · exact ctx.avoid.no16 h
  · exact ctx.avoid.no32 h
  · exact ctx.missing h

theorem next01 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target1.vertexCount target1.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors01[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact R10Seed1.Instance01.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f

theorem next07 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target7.vertexCount target7.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors07[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact R10Seed1.Instance07.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f

theorem next08 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target8.vertexCount target8.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors08[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact R10Seed1.Instance08.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f

theorem next09 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target9.vertexCount target9.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors09[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact R10Seed1.Instance09.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f

theorem next10 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target10.vertexCount target10.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors10[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨g⟩ := OldOrFresh.DegreeTwoCase.fresh_star_of_seed_copy G ctx.degree ctx.avoid f
  exact R10Seed1.Instance10.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive g

theorem next18 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target18.vertexCount target18.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors18[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact R10Seed1.Instance18.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f

theorem next19 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target19.vertexCount target19.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors19[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact R10Seed1.Instance19.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f

theorem next20 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target20.vertexCount target20.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors20[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact R10Seed1.Instance20.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f

theorem next21 (ctx : StageH3.Context G)
    (f : (OddContact.natEdgeGraph target21.vertexCount target21.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), successors21[index]? = some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  exact R10Seed1.Instance21.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f

theorem seed1_closed (ctx : StageH3.Context G) : StageH3.NoTargetCopy G target1 := by
  have c28 : StageH3.NoTargetCopy G target28 := closed28 ctx
  have c26 : StageH3.NoTargetCopy G target26 := closed26 ctx
  have c21 : StageH3.NoTargetCopy G target21 := by
    apply StageH3.close_from_next_suffix target21 successors21 (next21 ctx)
    intro target ht
    simp only [successors21, List.mem_cons, List.not_mem_nil, or_false] at ht
  have c20 : StageH3.NoTargetCopy G target20 := by
    apply StageH3.close_from_next_suffix target20 successors20 (next20 ctx)
    intro target ht
    simp only [successors20, List.mem_cons, List.not_mem_nil, or_false] at ht
  have c19 : StageH3.NoTargetCopy G target19 := by
    apply StageH3.close_from_next_suffix target19 successors19 (next19 ctx)
    intro target ht
    simp only [successors19, List.mem_cons, List.not_mem_nil, or_false] at ht
  have c18 : StageH3.NoTargetCopy G target18 := by
    apply StageH3.close_from_next_suffix target18 successors18 (next18 ctx)
    intro target ht
    simp only [successors18, List.mem_cons, List.not_mem_nil, or_false] at ht
  have c10 : StageH3.NoTargetCopy G target10 := by
    apply StageH3.close_from_next_suffix target10 successors10 (next10 ctx)
    intro target ht
    simp only [successors10, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact c20
    · exact c21
    · exact c28
  have c9 : StageH3.NoTargetCopy G target9 := by
    apply StageH3.close_from_next_suffix target9 successors09 (next09 ctx)
    intro target ht
    simp only [successors09, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    · exact c19
  have c8 : StageH3.NoTargetCopy G target8 := by
    apply StageH3.close_from_next_suffix target8 successors08 (next08 ctx)
    intro target ht
    simp only [successors08, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    · exact c26
  have c7 : StageH3.NoTargetCopy G target7 := by
    apply StageH3.close_from_next_suffix target7 successors07 (next07 ctx)
    intro target ht
    simp only [successors07, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    · exact c18
  have c1 : StageH3.NoTargetCopy G target1 := by
    apply StageH3.close_from_next_suffix target1 successors01 (next01 ctx)
    intro target ht
    simp only [successors01, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact c7
    · exact c8
    · exact c9
    · exact c10
  exact c1
end

theorem raw_seed1_closed : RawH3 := by
  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing hno32
  have ctx := StageH3.context_of_counterexample G hdeg hvt hbip h4 h6 h8 h10 h16 hno32 htriple hmissing
  exact seed1_closed ctx

#print axioms seed1_closed
#print axioms raw_seed1_closed
set_option pp.all true in
#check @raw_seed1_closed
end R10Seed1
