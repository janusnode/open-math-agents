import C3Split03Data
namespace C3Terminal03G04
open CoveredContact C3Split03
open C3Meta03 (edges)
def input032 : List Char := encodedInput [(18,51583507168559419023280181256282465219)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked032_box : PLift (checkEnumeration [] edges prune (state 32).1 (state 32).2 back input032=some []) := ⟨by decide +kernel⟩
theorem checked032 : checkEnumeration [] edges prune (state 32).1 (state 32).2 back input032=some [] := checked032_box.down
theorem evidence032 : EnumerationEvidence [] edges prune (state 32).1 (state 32).2 back := enumerationEvidence_of_checked checked032
#print axioms checked032
def input033 : List Char := encodedInput [(18,51583507168559419023280181256282465219)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked033_box : PLift (checkEnumeration [] edges prune (state 33).1 (state 33).2 back input033=some []) := ⟨by decide +kernel⟩
theorem checked033 : checkEnumeration [] edges prune (state 33).1 (state 33).2 back input033=some [] := checked033_box.down
theorem evidence033 : EnumerationEvidence [] edges prune (state 33).1 (state 33).2 back := enumerationEvidence_of_checked checked033
#print axioms checked033
def input034 : List Char := encodedInput [(18,44205457157322860083908512675300910019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked034_box : PLift (checkEnumeration [] edges prune (state 34).1 (state 34).2 back input034=some []) := ⟨by decide +kernel⟩
theorem checked034 : checkEnumeration [] edges prune (state 34).1 (state 34).2 back input034=some [] := checked034_box.down
theorem evidence034 : EnumerationEvidence [] edges prune (state 34).1 (state 34).2 back := enumerationEvidence_of_checked checked034
#print axioms checked034
def input035 : List Char := encodedInput [(18,44205457157322860083908512675300910019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked035_box : PLift (checkEnumeration [] edges prune (state 35).1 (state 35).2 back input035=some []) := ⟨by decide +kernel⟩
theorem checked035 : checkEnumeration [] edges prune (state 35).1 (state 35).2 back input035=some [] := checked035_box.down
theorem evidence035 : EnumerationEvidence [] edges prune (state 35).1 (state 35).2 back := enumerationEvidence_of_checked checked035
#print axioms checked035
def input036 : List Char := encodedInput [(18,49563416857152668819154000761458533315)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked036_box : PLift (checkEnumeration [] edges prune (state 36).1 (state 36).2 back input036=some []) := ⟨by decide +kernel⟩
theorem checked036 : checkEnumeration [] edges prune (state 36).1 (state 36).2 back input036=some [] := checked036_box.down
theorem evidence036 : EnumerationEvidence [] edges prune (state 36).1 (state 36).2 back := enumerationEvidence_of_checked checked036
#print axioms checked036
def input037 : List Char := encodedInput [(18,44205457157322899043431996349873923011)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked037_box : PLift (checkEnumeration [] edges prune (state 37).1 (state 37).2 back input037=some []) := ⟨by decide +kernel⟩
theorem checked037 : checkEnumeration [] edges prune (state 37).1 (state 37).2 back input037=some [] := checked037_box.down
theorem evidence037 : EnumerationEvidence [] edges prune (state 37).1 (state 37).2 back := enumerationEvidence_of_checked checked037
#print axioms checked037
def input038 : List Char := encodedInput [(64,515037496433403508360097666232342371644555246139403989524961730553255358674026301105782175507863592962256825846560136622837523634990019),(64,280397149734945411689730145079000838006889590725632677869407133223750971543552604341028377511490022857516624651146666311493949442025830),(14,164678160512004709683588569522)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked038_box : PLift (checkEnumeration [] edges prune (state 38).1 (state 38).2 back input038=some []) := ⟨by decide +kernel⟩
theorem checked038 : checkEnumeration [] edges prune (state 38).1 (state 38).2 back input038=some [] := checked038_box.down
theorem evidence038 : EnumerationEvidence [] edges prune (state 38).1 (state 38).2 back := enumerationEvidence_of_checked checked038
#print axioms checked038
def input039 : List Char := encodedInput [(18,44204369844953507234997665775963874243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked039_box : PLift (checkEnumeration [] edges prune (state 39).1 (state 39).2 back input039=some []) := ⟨by decide +kernel⟩
theorem checked039 : checkEnumeration [] edges prune (state 39).1 (state 39).2 back input039=some [] := checked039_box.down
theorem evidence039 : EnumerationEvidence [] edges prune (state 39).1 (state 39).2 back := enumerationEvidence_of_checked checked039
#print axioms checked039
end C3Terminal03G04
