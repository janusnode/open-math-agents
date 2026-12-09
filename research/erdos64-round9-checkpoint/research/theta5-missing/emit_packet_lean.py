"""Emit reviewable finite Lean data; Python output is never a theorem."""
from pathlib import Path
import json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
def edges(es):return '['+','.join('('+str(u)+','+str(v)+')'for u,v in es)+']'
def main():
 ts=json.loads((HERE/'CatalogueTargets.json').read_text())
 out=['import OddFoldChecker','','namespace ThetaFiveMissing.RowTargets','open OddContact','']
 for t in ts:
  out += [f'def target{t["id"]} : NextTarget := ⟨{t["vertexCount"]},{edges(t["edges"])}⟩']
 out += ['def targets : List NextTarget := ['+','.join('target'+str(t['id'])for t in ts)+']','end ThetaFiveMissing.RowTargets','']
 (HERE/'RowTargets.lean').write_text('\n'.join(out))
 out=['import RowTargets','import RowPrefix12Data','','namespace ThetaFiveMissing.Prefix12LeafPackets','open OddContact','open RowPrefix12Data','']
 for port in [9,14]:
  p=json.loads((HERE/f'row-packets/stage2-1-2-star-none-port-{port}.json').read_text())
  out += [f'def input{port} : List Char := "{p["input"]}".toList','set_option maxRecDepth 100000 in','set_option maxHeartbeats 8000000 in',f'theorem leaves{port}_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 1)',f'    (extensionEdges {edges(p["edges"])} (cycleLabel state.2))',f'    {edges([]) if False else "[]"} (cycleLabel state.2)) expected{port} input{port}=some [] := by decide','',f'theorem enumeration{port}_checked : checkEnumeration (RowTargets.targets.drop 1)',f'    {edges(p["edges"])} [] allow prune S (rootM {port}) faces input{port}=some [] := by',f'  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM {port}) faces=expected{port} from stream{port}_exact]',f'  exact leaves{port}_checked','']
 out += ['#print axioms enumeration9_checked','#print axioms enumeration14_checked','end ThetaFiveMissing.Prefix12LeafPackets','']
 (HERE/'Prefix12LeafPackets.lean').write_text('\n'.join(out))
 print('emitted RowTargets and Prefix12LeafPackets')
if __name__=='__main__':main()
