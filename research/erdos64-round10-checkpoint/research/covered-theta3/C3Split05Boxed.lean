import C3Meta05
import CoveredEnumerationSplit
import CoveredEncodedInput
namespace C3Split05
open CoveredContact
open OddContact (allNecessaryPrune)
open C3Meta05
def targets := C3Targets.targets.drop 6
def prune := allNecessaryPrune neighbors center lengths
def front := (CoveredContact.faceFunctions faces).take 6
def back := (CoveredContact.faceFunctions faces).drop 6
def support : Finset (Fin 43) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,30,31,32,33,34,35,36,37}
def contacts : Fin 16 → Fin 12 → Option (Fin 43) := ![![some 3,some 2,some 37,none,none,none,none,none,none,none,none,some 12],![some 3,some 2,some 37,some 36,none,none,none,none,none,none,none,some 12],![some 3,some 2,some 37,some 36,some 35,none,none,none,none,none,none,some 12],![some 3,some 2,some 37,some 36,some 35,some 34,some 33,some 32,none,none,none,some 12],![some 3,some 2,some 37,none,none,none,none,none,none,none,some 13,some 12],![some 3,some 2,some 37,some 36,none,none,none,none,none,none,some 13,some 12],![some 3,some 2,some 37,some 36,some 35,none,none,none,none,none,some 13,some 12],![some 3,some 2,some 37,some 36,some 35,some 34,some 33,some 32,none,none,some 13,some 12],![some 3,some 2,some 37,none,none,none,none,none,none,none,none,some 4],![some 3,some 2,some 37,some 36,none,none,none,none,none,none,none,some 4],![some 3,some 2,some 37,some 36,some 35,none,none,none,none,none,none,some 4],![some 3,some 2,some 37,some 36,some 35,some 34,some 33,some 32,none,none,none,some 4],![some 3,some 2,some 37,none,none,none,none,none,none,none,some 5,some 4],![some 3,some 2,some 37,some 36,none,none,none,none,none,none,some 5,some 4],![some 3,some 2,some 37,some 36,some 35,none,none,none,none,none,some 5,some 4],![some 3,some 2,some 37,some 36,some 35,some 34,some 33,some 32,none,none,some 5,some 4]]
def state (i : Fin 16) : CoveredContact.PartialState (Fin 43) := (support,contacts i)
def frontier : List (CoveredContact.PartialState (Fin 43)) := (List.finRange 16).map state
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def root_prune_box : PLift (prune (S,rootContact portP center portQ)=true) := ⟨by decide +kernel⟩

theorem root_prune : prune (S,rootContact portP center portQ)=true := root_prune_box.down
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def frontier_checked_box : PLift (enumerateStates prune S (rootContact portP center portQ) front=frontier) := ⟨by decide +kernel⟩

theorem frontier_checked : enumerateStates prune S (rootContact portP center portQ) front=frontier := frontier_checked_box.down
theorem faces_split : front++back=CoveredContact.faceFunctions faces := List.take_append_drop _ _
#print axioms root_prune
#print axioms frontier_checked
end C3Split05
