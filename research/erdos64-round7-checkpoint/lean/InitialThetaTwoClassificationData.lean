import InitialThetaTwoEnumeration
import FullTurnRawCatalog
import FullTurnCertificateConsumer
import FullTurnRawPatchBridge

/-! Complete initial finite classification. All streams and label maps are checked
by kernel reduction. Only the named A/B/C faces precede D. -/

namespace FullTurnCertificate
open SimpleGraph Function
open Fin.NatCast

def initialRawSeedTargets : List NextTarget :=
  [rawPatch0.target,rawPatch1.target,rawPatch2.target,rawPatch3.target,rawPatch4.target,rawPatch5.target,rawPatch6.target,rawPatch7.target]

def initialTriple2 : RawPatchData :=
  mkRawPatch 30 "010B0K121L232C3445566778899AABBTCDDEEFFGGHHIIJJKLMMNNOOPPQQRRSST" ["0123456789AB","012CDEFGHIJK","01LMNOPQRSTB"] (2,1,21) "" ""

set_option maxRecDepth 100000 in
theorem initialTriple2_positive : PatchPositive initialTriple2 := by decide

def initialTriple6 : RawPatchData :=
  mkRawPatch 26 "010B0K121L232C34455667787P899AABCDDEEFFGGHHIIJJKLMMNNOOP" ["0123456789AB","012CDEFGHIJK","01LMNOP789AB"] (2,1,21) "" ""

set_option maxRecDepth 100000 in
theorem initialTriple6_positive : PatchPositive initialTriple6 := by decide

def initialTripleTargets : List NextTarget := [initialTriple2.target,initialTriple6.target]

def initialCStates : List (PartialState (Fin 22)) :=
  enumerateStates (fun _ => true) (assignmentSupport initialRootAssignment)
    initialRootAssignment initialFaceFunctions

def initialCStream : String := "N00123456789ABCDEFGHIJKLPQRSTUVWN10123456789ABCDEFGHIJKLPQRS"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialC_checked :
    checkStates initialTripleTargets initialThetaTwoEdges initialCStates initialCStream.toList=some [] := by decide

def initialD2States : List (PartialState (Fin 30)) :=
  enumerateStates (fun _ => true) (assignmentSupport (patchRootAssignment initialTriple2 initialTriple2_positive))
    (patchRootAssignment initialTriple2 initialTriple2_positive)
    (patchFaceFunctions initialTriple2 initialTriple2_positive)

def initialD2Stream : String := "D213CfD213CfD213CfN2210KJIHGFEDCBA9876543LXYZabcdeMNOPQRSTN3210KJIHGFEDCBA9876543LMYZabcdeNOPQRSTT3210BA9876543210BTSRQcdeCN40123456789ABCDEFGHIJKLMNOPQRSTXYZaT301LMNOPQRSTB01LMYZaGHIJKN0210BA9876543KJIHGFEDCLXYZabcdeMNOPQRSTN1210BA9876543KJIHGFEDCLMYZabcdeNOPQRSTCG3456789ABTSRQcdeT3B01LMNOPQRSTB01LXYZa789ACG789ABTSRQPONMYZa"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialD2_checked :
    checkStates initialRawSeedTargets initialTriple2.target.edges initialD2States initialD2Stream.toList=some [] := by decide

def initialD6States : List (PartialState (Fin 26)) :=
  enumerateStates (fun _ => true) (assignmentSupport (patchRootAssignment initialTriple6 initialTriple6_positive))
    (patchRootAssignment initialTriple6 initialTriple6_positive)
    (patchFaceFunctions initialTriple6 initialTriple6_positive)

def initialD6Stream : String := "D213CbD213CbN421LTUVWXYZaCMNOP765430KJIHGFEDBA98T321LMNOP7654321LMUVWXYZaCN721LMNOP76543TUVWGFEDC0BA98KJIHT301LMNOP789AB01LMUVWGHIJKT3321LMNOP7654321LTUVWXYZaCG34567PONMUVWXYZaN5210BA9876543KJIHGFEDCLMNOP"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem initialD6_checked :
    checkStates initialRawSeedTargets initialTriple6.target.edges initialD6States initialD6Stream.toList=some [] := by decide

#print axioms initialC_checked
#print axioms initialD2_checked
#print axioms initialD6_checked
end FullTurnCertificate
