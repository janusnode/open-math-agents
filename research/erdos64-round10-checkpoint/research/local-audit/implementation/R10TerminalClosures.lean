import R10ClosureCommon
import TerminalTurnCertificates
/-! The three exact full-turn terminal closures used by the final stage. -/
namespace MissingSeedClosure
open SimpleGraph Function OddContact OldOrFresh ThetaFiveMissing
open RowTargets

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

theorem terminal_suffix_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : ClosedList G (targets.drop 26) := by
  change ClosedList G [target26,target27,target28]
  exact closedList_cons (terminal26_closed ctx)
    (closedList_cons (terminal27_closed ctx) (closedList_cons (terminal28_closed ctx) closedList_nil))


#print axioms terminal_suffix_closed
end MissingSeedClosure
