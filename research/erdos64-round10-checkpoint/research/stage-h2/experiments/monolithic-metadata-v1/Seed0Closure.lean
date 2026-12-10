import StageH2Common
import StageH2Target
import Seed0PrefixActual
import Seed0Row03Instance
import Seed0Row04Instance
import Seed0Row05Instance
import Seed0Row06Instance
import Seed0Row16Instance
import Seed0Row17Instance

/-! Concrete closure of seed0's seven-node reachable subgraph. Each row has
its own checked immediate-successor table; no unrelated no-copy premise occurs. -/
namespace StageH2
open SimpleGraph OddContact Targets

theorem closed_nil {V : Type*} {G : SimpleGraph V} : ClosedList G [] := by
  intro target ht
  cases ht

set_option maxRecDepth 100000 in
theorem seed0_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target0 := by
  have c17 : NoTargetCopy G target17 :=
    close_from_next_suffix target17 []
      (Row17Instance.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive) closed_nil
  have c16 : NoTargetCopy G target16 :=
    close_from_next_suffix target16 []
      (Row16Instance.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive) closed_nil
  have c6 : NoTargetCopy G target6 :=
    close_from_next_suffix target6 [target17]
      (Row06Instance.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive)
      (closedList_cons c17 closed_nil)
  have c5 : NoTargetCopy G target5 :=
    close_from_next_suffix target5 []
      (Row05Instance.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive) closed_nil
  have c4 : NoTargetCopy G target4 :=
    close_from_next_suffix target4 []
      (Row04Instance.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive) closed_nil
  have c3 : NoTargetCopy G target3 :=
    close_from_next_suffix target3 [target16]
      (Row03Instance.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive)
      (closedList_cons c16 closed_nil)
  exact close_from_next_suffix target0 [target3,target4,target5,target6]
    (PrefixActual.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive)
    (closedList_cons c3 (closedList_cons c4 (closedList_cons c5 (closedList_cons c6 closed_nil))))

set_option maxRecDepth 100000 in
theorem raw_h2 : RawH2 := by
  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing h32
  exact seed0_closed
    (context_of_counterexample G hdeg hvt hbip h4 h6 h8 h10 h16 h32 htriple hmissing)

#print axioms seed0_closed
#print axioms raw_h2
end StageH2
