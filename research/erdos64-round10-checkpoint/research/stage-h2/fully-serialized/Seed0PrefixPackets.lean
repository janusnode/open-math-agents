import Seed0Targets
import PackedLeafInput
import RowPrefix12Data

namespace StageH2.PrefixPackets
open OddContact
open ThetaFiveMissing.RowPrefix12Data

def input9 : List Char := OddContact.leafChars 266 0x3436585dd70a04920718510040c8607de75c6585d65544d24503ce34c2ca2481c61440c20400573434503ce0492165544d208040c8e28607de6585d65544d24503ce34c2ca2481c61440c20400173436585e181f79d70a2cc08040c3434503ce0492165544d208040c1051872238985d65544d208040c3436585d68a320904a2cc08040c3436585d655f79d70a2cc08040c3434503ce0492238944d208040c1051872238a18165544d208040c8e28607de75c6585d65544d24503ce34c2ca2481c61440c2040097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves9_checked : PLift (foldStates (fun state => checkLeaf (StageH2.Targets.successors00)
    (extensionEdges [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)] (cycleLabel state.2))
    [] (cycleLabel state.2)) expected9 input9=some []) := ⟨by decide +kernel⟩

theorem enumeration9_checked : checkEnumeration (StageH2.Targets.successors00)
    [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)] [] allow prune S (rootM 9) faces input9=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 9) faces=expected9 from stream9_exact]
  exact leaves9_checked.down

def input14 : List Char := OddContact.leafChars 156 0x79f8218a36585d65544d24503ce34c2ca2481c61440c20400d73436585d65544d208c2ca71d79f8214503ce04920718510080c3436585d655f79d70a2cc08040c10518720904e3e38944d208040c3434503e38a18165544d208040c3436585d65544d208c2ca71d79f8218a33ce04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves14_checked : PLift (foldStates (fun state => checkLeaf (StageH2.Targets.successors00)
    (extensionEdges [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)] (cycleLabel state.2))
    [] (cycleLabel state.2)) expected14 input14=some []) := ⟨by decide +kernel⟩

theorem enumeration14_checked : checkEnumeration (StageH2.Targets.successors00)
    [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)] [] allow prune S (rootM 14) faces input14=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 14) faces=expected14 from stream14_exact]
  exact leaves14_checked.down

#print axioms enumeration9_checked
#print axioms enumeration14_checked
end StageH2.PrefixPackets
