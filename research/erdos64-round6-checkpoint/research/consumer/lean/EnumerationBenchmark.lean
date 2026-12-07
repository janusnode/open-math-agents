import FullTurnEnumeration
namespace FullTurnCertificate
open Fin.NatCast
def benchmarkFaces : List (Fin 12 → Fin 38) := [![0,1,2,3,4,5,6,7,8,9,10,11],![0,1,2,12,13,14,15,16,17,18,19,20],![0,1,21,22,23,24,25,26,27,28,29,11],![1,2,3,37,36,35,34,33,32,31,30,21]]
def benchmarkRoot : Fin 12 → Option (Fin 38) := ![some 11,some 0,some 20,none,none,none,none,none,none,none,none,none]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem benchmarkLength : (enumerateStates (fun _ => true) {11,0,20} benchmarkRoot benchmarkFaces).length=1409 := by decide
#print axioms benchmarkLength
end FullTurnCertificate
