"""Generate concrete second-seed closure, with every transition discharged."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;D=R/'stage-h3';sys.path.insert(0,str(R/'local-audit/implementation'))
import packed_row_transform as transform
rows=[1,7,8,9,10,18,19,20,21]
out=['import StageH3Common','import RawSeed1Target','import TerminalTurnCertificates','import DegreeTwoOldCases']
out+=['import Seed1Instance'+f'{i:02}' for i in rows]
out+=['','namespace R10Seed1','open SimpleGraph Function OddContact','','section','variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]','']
for index,leaf in [(26,'Leaf090'),(28,'Leaf127')]:
    out+=['theorem closed'+str(index)+' (ctx : StageH3.Context G) : StageH3.NoTargetCopy G target'+str(index)+' := by',
          '  rintro ⟨f⟩','  rcases ThetaFiveMissing.RemainingLeafCertificates.'+leaf+'.outcome G f ctx.degree ctx.transitive with h | h | h',
          '  · exact ctx.avoid.no16 h','  · exact ctx.avoid.no32 h','  · exact ctx.missing h','']
for index in rows:
    suffix=f'{index:02}'
    out+=['theorem next'+suffix+' (ctx : StageH3.Context G)',
      '    (f : (OddContact.natEdgeGraph target'+str(index)+'.vertexCount target'+str(index)+'.edges).Copy G) :',
      '    ∃ (index : ℕ) (target : NextTarget), successors'+suffix+'[index]? = some target ∧',
      '      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G := by']
    if index==10:out+=['  obtain ⟨g⟩ := OldOrFresh.DegreeTwoCase.fresh_star_of_seed_copy G ctx.degree ctx.avoid f']
    out+=['  exact R10Seed1.Instance'+suffix+'.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive '+('g' if index==10 else 'f'),'']
out+=['theorem seed1_closed (ctx : StageH3.Context G) : StageH3.NoTargetCopy G target1 := by',
      '  have c28 : StageH3.NoTargetCopy G target28 := closed28 ctx',
      '  have c26 : StageH3.NoTargetCopy G target26 := closed26 ctx']
for index in reversed(rows):
    suffix=f'{index:02}';succ=transform.successors_for_row(index)
    out+=['  have c'+str(index)+' : StageH3.NoTargetCopy G target'+str(index)+' := by',
      '    apply StageH3.close_from_next_suffix target'+str(index)+' successors'+suffix+' (next'+suffix+' ctx)',
      '    intro target ht','    simp only [successors'+suffix+', List.mem_cons, List.not_mem_nil, or_false] at ht']
    if succ:
        out+=['    rcases ht with '+' | '.join('rfl' for _ in succ)]
        out+=['    · exact c'+str(k) for k in succ]
out+=['  exact c1','end','','theorem raw_seed1_closed : RawH3 := by',
  '  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing hno32',
  '  have ctx := StageH3.context_of_counterexample G hdeg hvt hbip h4 h6 h8 h10 h16 hno32 htriple hmissing',
  '  exact seed1_closed ctx','','#print axioms seed1_closed','#print axioms raw_seed1_closed',
  'set_option pp.all true in','#check @raw_seed1_closed','end R10Seed1','']
(D/'Seed1Closure.lean').write_text('\n'.join(out));print('Generated Seed1Closure.lean')
