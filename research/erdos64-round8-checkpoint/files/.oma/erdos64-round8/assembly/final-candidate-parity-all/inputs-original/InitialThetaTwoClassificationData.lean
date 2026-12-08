import InitialThetaTwoEnumeration
import FullTurnRawCatalog
import FullTurnCertificateConsumer
import FullTurnRawPatchBridge
namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast
def initialRawSeedTargets : List NextTarget :=
  [rawPatch0.target,rawPatch1.target,rawPatch2.target,rawPatch3.target,rawPatch4.target,rawPatch5.target,rawPatch6.target,rawPatch7.target]
def initialTriple2 : RawPatchData :=
  ⟨⟨30,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,29),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),(23,24),(24,25),(25,26),(26,27),(27,28),(28,29)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,26,27,28,29,11]],(2,1,21),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
theorem initialTriple2_positive : PatchPositive initialTriple2 := by decide
def initialTriple6 : RawPatchData :=
  ⟨⟨26,[(0,1),(0,11),(0,20),(1,2),(1,21),(2,3),(2,12),(3,4),(4,5),(5,6),(6,7),(7,8),(7,25),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19),(19,20),(21,22),(22,23),(23,24),(24,25)]⟩,[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15,16,17,18,19,20],[0,1,21,22,23,24,25,7,8,9,10,11]],(2,1,21),String.ofList [],String.ofList []⟩
set_option maxRecDepth 100000 in
theorem initialTriple6_positive : PatchPositive initialTriple6 := by decide
def initialTripleTargets : List NextTarget := [initialTriple2.target,initialTriple6.target]
def initialCStates : List (PartialState (Fin 22)) :=
  enumerateStates (fun _ => true) (assignmentSupport initialRootAssignment)
    initialRootAssignment initialFaceFunctions
def initialCStream : String := String.ofList ([78,48,48,49,50,51,52,53,54,55,56,57,65,66,67,68,69,70,71,72,73,74,75,76,80,81,82,83,84,85,86,87,78,49,48,49,50,51,52,53,54,55,56,57,65,66,67,68,69,70,71,72,73,74,75,76,80,81,82,83].map Char.ofNat)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialC_checked :
    checkStates initialTripleTargets initialThetaTwoEdges initialCStates initialCStream.toList=some [] := by decide
def initialD2States : List (PartialState (Fin 30)) :=
  enumerateStates (fun _ => true) (assignmentSupport (patchRootAssignment initialTriple2 initialTriple2_positive))
    (patchRootAssignment initialTriple2 initialTriple2_positive)
    (patchFaceFunctions initialTriple2 initialTriple2_positive)
def initialD2Stream : String := String.ofList ([68,50,49,51,67,102,68,50,49,51,67,102,68,50,49,51,67,102,78,50,50,49,48,75,74,73,72,71,70,69,68,67,66,65,57,56,55,54,53,52,51,76,88,89,90,97,98,99,100,101,77,78,79,80,81,82,83,84,78,51,50,49,48,75,74,73,72,71,70,69,68,67,66,65,57,56,55,54,53,52,51,76,77,89,90,97,98,99,100,101,78,79,80,81,82,83,84,84,51,50,49,48,66,65,57,56,55,54,53,52,51,50,49,48,66,84,83,82,81,99,100,101,67,78,52,48,49,50,51,52,53,54,55,56,57,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,88,89,90,97,84,51,48,49,76,77,78,79,80,81,82,83,84,66,48,49,76,77,89,90,97,71,72,73,74,75,78,48,50,49,48,66,65,57,56,55,54,53,52,51,75,74,73,72,71,70,69,68,67,76,88,89,90,97,98,99,100,101,77,78,79,80,81,82,83,84,78,49,50,49,48,66,65,57,56,55,54,53,52,51,75,74,73,72,71,70,69,68,67,76,77,89,90,97,98,99,100,101,78,79,80,81,82,83,84,67,71,51,52,53,54,55,56,57,65,66,84,83,82,81,99,100,101,84,51,66,48,49,76,77,78,79,80,81,82,83,84,66,48,49,76,88,89,90,97,55,56,57,65,67,71,55,56,57,65,66,84,83,82,81,80,79,78,77,89,90,97].map Char.ofNat)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialD2_checked :
    checkStates initialRawSeedTargets initialTriple2.target.edges initialD2States initialD2Stream.toList=some [] := by decide
def initialD6States : List (PartialState (Fin 26)) :=
  enumerateStates (fun _ => true) (assignmentSupport (patchRootAssignment initialTriple6 initialTriple6_positive))
    (patchRootAssignment initialTriple6 initialTriple6_positive)
    (patchFaceFunctions initialTriple6 initialTriple6_positive)
def initialD6Stream : String := String.ofList ([68,50,49,51,67,98,68,50,49,51,67,98,78,52,50,49,76,84,85,86,87,88,89,90,97,67,77,78,79,80,55,54,53,52,51,48,75,74,73,72,71,70,69,68,66,65,57,56,84,51,50,49,76,77,78,79,80,55,54,53,52,51,50,49,76,77,85,86,87,88,89,90,97,67,78,55,50,49,76,77,78,79,80,55,54,53,52,51,84,85,86,87,71,70,69,68,67,48,66,65,57,56,75,74,73,72,84,51,48,49,76,77,78,79,80,55,56,57,65,66,48,49,76,77,85,86,87,71,72,73,74,75,84,51,51,50,49,76,77,78,79,80,55,54,53,52,51,50,49,76,84,85,86,87,88,89,90,97,67,71,51,52,53,54,55,80,79,78,77,85,86,87,88,89,90,97,78,53,50,49,48,66,65,57,56,55,54,53,52,51,75,74,73,72,71,70,69,68,67,76,77,78,79,80].map Char.ofNat)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialD6_checked :
    checkStates initialRawSeedTargets initialTriple6.target.edges initialD6States initialD6Stream.toList=some [] := by decide
end FullTurnCertificate
