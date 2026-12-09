from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
def main():
 groups={}
 for item in json.loads((HERE/'RowPacketManifest.json').read_text())['packets']:
  d=json.loads((HERE/item['file']).read_text());groups.setdefault(d['sourceTarget'],[]).append(d)
 for sourceid,ps in sorted(groups.items()):
  if not sourceid:continue
  p=ps[0];n=p['oldLabelCount'];k=len(p['faces']);m=sum(p['center']in c for c in p['faces']);ports=sorted(q['other']for q in ps);tag=f'{sourceid:02d}'
  fields={'edges':'edges','bounds':'by decide','center':'center','anchor':'anchor','portP':'portP','portQ':'portQ','adj_anchor':'adj_anchor','adj_portP':'adj_portP','adj_portQ':'adj_portQ','distinctAP':'anchor_ne_portP','distinctAQ':'anchor_ne_portQ','distinctPQ':'ports_ne','k':str(k),'indexed':'indexed','copies':'copies','copies_indexed':'copies_indexed','links':'links','stored':'stored','shared':'links_shared','unique':'phases_unique','phase':'phase','phase_binding':'phase_binding','centerFace':'centerFace','centerPos':'centerPos','centerFace_eq':'centerFace_eq','centerMate_eq':'centerMate_eq','familyVertex':'supportVertex','family':'family','knownCount':str(m),'known':'known','known_small':'by decide','known_at_center':'known_at_center','S':'S','root_supportP':'root_supportP','root_supportQ':'root_supportQ','faces_cover':'faces_cover','neighbors':'neighbors','neighbors_valid':'neighbors_valid','oracle':'oracle','oracle_valid':'oracle_valid','lengths':'lengths','lengths_valid':'lengths_valid','targets':f'RowTargets.targets.drop {sourceid+1}','inputP':f'input{ports[0]}','inputQ':f'input{ports[1]}','checkedP':f'enumeration{ports[0]}_checked','checkedQ':f'enumeration{ports[1]}_checked'}
  out=[f'import RowData{tag}','import OddActualRow','',f'namespace ThetaFiveMissing.RowInstance{tag}','open SimpleGraph Function OddContact',f'open RowData{tag}','',f'def row : CertifiedRow {n} where']+['  '+key+' := '+value for key,value in fields.items()]+['','theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]','    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)','    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)','    (f : H.Copy G) :',f'    ∃ (index : ℕ) (target : NextTarget), (RowTargets.targets.drop {sourceid+1})[index]?=some target ∧','      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=','  row.next_copy avoid hm hdeg hvt f','','#print axioms next_copy',f'end ThetaFiveMissing.RowInstance{tag}','']
  (HERE/f'RowInstance{tag}.lean').write_text('\n'.join(out))
 print('emitted25RowInstance modules')
if __name__=='__main__':main()
