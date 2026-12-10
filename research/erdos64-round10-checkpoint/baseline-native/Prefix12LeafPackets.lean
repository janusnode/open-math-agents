import RowTargets
import RowPrefix12Data

namespace ThetaFiveMissing.Prefix12LeafPackets
open OddContact
open RowPrefix12Data

def input9 : List Char := "N40123456789ABCDEFGHIJKLMNOPSTUVWXYZCG02IJKLMWXYZ87654CG02IJKYZ891EFGH3DCG02CBASTUVLMNOP3DCG02CBA198ZYMNOP3DCG02IJKLMNOYZ87654CG02IJKLM891EFGH3DCG02CBASTUVWXNOP3DN20123456789ABCDEFGHIJKLMNOPUVWXYZCG02IJKLM891EFGH3DN30123456789ABCDEFGHIJKLMNOPSTUVWXCG04567891ASTNOP3D".toList
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves9_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 1)
    (extensionEdges [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)] (cycleLabel state.2))
    [] (cycleLabel state.2)) expected9 input9=some [] := by decide

theorem enumeration9_checked : checkEnumeration (RowTargets.targets.drop 1)
    [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)] [] allow prune S (rootM 9) faces input9=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 9) faces=expected9 from stream9_exact]
  exact leaves9_checked

def input14 : List Char := "CW04567891EFZYXWVUTSABC2IJKLMNOP3DCG02IJKLMWXYZFGH3DCG02IJKYZFE1987654CG02CBASTUVLMNOP3DCW04567891EFGHXWVUTSABC2IJKLMNOP3DN50123456789ABCDEFGHIJKLMNOPZYXWVU".toList
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leaves14_checked : foldStates (fun state => checkLeaf (RowTargets.targets.drop 1)
    (extensionEdges [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)] (cycleLabel state.2))
    [] (cycleLabel state.2)) expected14 input14=some [] := by decide

theorem enumeration14_checked : checkEnumeration (RowTargets.targets.drop 1)
    [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)] [] allow prune S (rootM 14) faces input14=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 14) faces=expected14 from stream14_exact]
  exact leaves14_checked

#print axioms enumeration9_checked
#print axioms enumeration14_checked
end ThetaFiveMissing.Prefix12LeafPackets
