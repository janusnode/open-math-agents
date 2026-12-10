import C3Split01Data
namespace C3Part01G06
open CoveredContact C3Split01
open C3Meta01 (edges)
def input036 : List Char := encodedInput [(18,49563416857152671198929227357973390275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked036_box : PLift (checkEnumeration targets edges prune (state 36).1 (state 36).2 back input036=some []) := ⟨by decide +kernel⟩
theorem checked036 : checkEnumeration targets edges prune (state 36).1 (state 36).2 back input036=some [] := checked036_box.down
theorem evidence036 : EnumerationEvidence targets edges prune (state 36).1 (state 36).2 back := enumerationEvidence_of_checked checked036
#print axioms checked036
def input037 : List Char := encodedInput [(64,400574704885951347452028812587761915291047956601227866862761122142878635436151855593386768379442163580360307540080335140909156928332739),(8,37443478664916055)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked037_box : PLift (checkEnumeration targets edges prune (state 37).1 (state 37).2 back input037=some []) := ⟨by decide +kernel⟩
theorem checked037 : checkEnumeration targets edges prune (state 37).1 (state 37).2 back input037=some [] := checked037_box.down
theorem evidence037 : EnumerationEvidence targets edges prune (state 37).1 (state 37).2 back := enumerationEvidence_of_checked checked037
#print axioms checked037
def input038 : List Char := encodedInput [(64,515037496433403508360097666232342371661643142426771270184121904202611775590847937285389578543850302860316577579794730253841751104826307),(64,291842730232241549534722240132313537251938330390873908334194550864606120562102063458925764570701986750998980459105859478653969584417128),(64,470281414272636098313212811899586015750221596375663869828233068421516772710920667635687433214318503220214058849329891184031307670592180),(64,558721148127981138088657081032322023734106050514284682856806446698507871609338973084946554797429855926887319604868079411223499281295955),(64,480698721875220084622074202445606155210795666655368640634193894453988962638868866854979684697726158833201197064828869331496014271901025),(2,8513)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked038_box : PLift (checkEnumeration targets edges prune (state 38).1 (state 38).2 back input038=some []) := ⟨by decide +kernel⟩
theorem checked038 : checkEnumeration targets edges prune (state 38).1 (state 38).2 back input038=some [] := checked038_box.down
theorem evidence038 : EnumerationEvidence targets edges prune (state 38).1 (state 38).2 back := enumerationEvidence_of_checked checked038
#print axioms checked038
def input039 : List Char := encodedInput [(64,400574704885951347452028804723462668971052292619818940363393937053248690606620053361890544087508571026749617559383438412551553412768707),(26,3185260579245835993318723698718669803761444895868745194)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked039_box : PLift (checkEnumeration targets edges prune (state 39).1 (state 39).2 back input039=some []) := ⟨by decide +kernel⟩
theorem checked039 : checkEnumeration targets edges prune (state 39).1 (state 39).2 back input039=some [] := checked039_box.down
theorem evidence039 : EnumerationEvidence targets edges prune (state 39).1 (state 39).2 back := enumerationEvidence_of_checked checked039
#print axioms checked039
def input040 : List Char := encodedInput [(64,400574704885951347452028804723462668672014107590891528828090898189511394558726243260142615067174703854642562757035121653711892518806467),(26,3185260579245833015848013140507114499233629867896894919)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked040_box : PLift (checkEnumeration targets edges prune (state 40).1 (state 40).2 back input040=some []) := ⟨by decide +kernel⟩
theorem checked040 : checkEnumeration targets edges prune (state 40).1 (state 40).2 back input040=some [] := checked040_box.down
theorem evidence040 : EnumerationEvidence targets edges prune (state 40).1 (state 40).2 back := enumerationEvidence_of_checked checked040
#print axioms checked040
def input041 : List Char := encodedInput [(36,4216389200210262987267400967675913591916387166429715815297093036182260687811)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked041_box : PLift (checkEnumeration targets edges prune (state 41).1 (state 41).2 back input041=some []) := ⟨by decide +kernel⟩
theorem checked041 : checkEnumeration targets edges prune (state 41).1 (state 41).2 back input041=some [] := checked041_box.down
theorem evidence041 : EnumerationEvidence targets edges prune (state 41).1 (state 41).2 back := enumerationEvidence_of_checked checked041
#print axioms checked041
def input042 : List Char := encodedInput [(18,49563416857152625174594489348057211843)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked042_box : PLift (checkEnumeration targets edges prune (state 42).1 (state 42).2 back input042=some []) := ⟨by decide +kernel⟩
theorem checked042 : checkEnumeration targets edges prune (state 42).1 (state 42).2 back input042=some [] := checked042_box.down
theorem evidence042 : EnumerationEvidence targets edges prune (state 42).1 (state 42).2 back := enumerationEvidence_of_checked checked042
#print axioms checked042
def input043 : List Char := encodedInput [(36,4216389200210762428802621667393623381394281424758520643065751937032202757059)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked043_box : PLift (checkEnumeration targets edges prune (state 43).1 (state 43).2 back input043=some []) := ⟨by decide +kernel⟩
theorem checked043 : checkEnumeration targets edges prune (state 43).1 (state 43).2 back input043=some [] := checked043_box.down
theorem evidence043 : EnumerationEvidence targets edges prune (state 43).1 (state 43).2 back := enumerationEvidence_of_checked checked043
#print axioms checked043
end C3Part01G06
