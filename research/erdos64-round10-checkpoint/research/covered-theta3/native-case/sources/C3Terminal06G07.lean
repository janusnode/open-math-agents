import C3Split06Data
namespace C3Terminal06G07
open CoveredContact C3Split06
open C3Meta06 (edges)
def input035 : List Char := encodedInput [(54,319915139653940655367601616634295088741034262737609454097909448960700079577722975069163752100180731778128126157763)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked035_box : PLift (checkEnumeration [] edges prune (state 35).1 (state 35).2 back input035=some []) := ⟨by decide +kernel⟩
theorem checked035 : checkEnumeration [] edges prune (state 35).1 (state 35).2 back input035=some [] := checked035_box.down
theorem evidence035 : EnumerationEvidence [] edges prune (state 35).1 (state 35).2 back := enumerationEvidence_of_checked checked035
#print axioms checked035
def input036 : List Char := encodedInput [(54,319915139653940569928120179797891792940166015955524715723676305831522829667697797428764491886809051030196553786307)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked036_box : PLift (checkEnumeration [] edges prune (state 36).1 (state 36).2 back input036=some []) := ⟨by decide +kernel⟩
theorem checked036 : checkEnumeration [] edges prune (state 36).1 (state 36).2 back input036=some [] := checked036_box.down
theorem evidence036 : EnumerationEvidence [] edges prune (state 36).1 (state 36).2 back := enumerationEvidence_of_checked checked036
#print axioms checked036
def input037 : List Char := encodedInput [(18,44205465733888133822705348673687790531)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked037_box : PLift (checkEnumeration [] edges prune (state 37).1 (state 37).2 back input037=some []) := ⟨by decide +kernel⟩
theorem checked037 : checkEnumeration [] edges prune (state 37).1 (state 37).2 back input037=some [] := checked037_box.down
theorem evidence037 : EnumerationEvidence [] edges prune (state 37).1 (state 37).2 back := enumerationEvidence_of_checked checked037
#print axioms checked037
def input038 : List Char := encodedInput [(36,3760491736738956016740939083541758040519610408557655905128211083157444502467)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked038_box : PLift (checkEnumeration [] edges prune (state 38).1 (state 38).2 back input038=some []) := ⟨by decide +kernel⟩
theorem checked038 : checkEnumeration [] edges prune (state 38).1 (state 38).2 back input038=some [] := checked038_box.down
theorem evidence038 : EnumerationEvidence [] edges prune (state 38).1 (state 38).2 back := enumerationEvidence_of_checked checked038
#print axioms checked038
def input039 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked039_box : PLift (checkEnumeration [] edges prune (state 39).1 (state 39).2 back input039=some []) := ⟨by decide +kernel⟩
theorem checked039 : checkEnumeration [] edges prune (state 39).1 (state 39).2 back input039=some [] := checked039_box.down
theorem evidence039 : EnumerationEvidence [] edges prune (state 39).1 (state 39).2 back := enumerationEvidence_of_checked checked039
#print axioms checked039
def input040 : List Char := encodedInput [(36,3760491736738956016740939083541758040514252448882740578791783887037914686403)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked040_box : PLift (checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some []) := ⟨by decide +kernel⟩
theorem checked040 : checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some [] := checked040_box.down
theorem evidence040 : EnumerationEvidence [] edges prune (state 40).1 (state 40).2 back := enumerationEvidence_of_checked checked040
#print axioms checked040
end C3Terminal06G07
