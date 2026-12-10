import C3Split06Data
namespace C3Terminal06G11
open CoveredContact C3Split06
open C3Meta06 (edges)
def input058 : List Char := encodedInput [(18,49563416857152625007120247108844397507)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked058_box : PLift (checkEnumeration [] edges prune (state 58).1 (state 58).2 back input058=some []) := ⟨by decide +kernel⟩
theorem checked058 : checkEnumeration [] edges prune (state 58).1 (state 58).2 back input058=some [] := checked058_box.down
theorem evidence058 : EnumerationEvidence [] edges prune (state 58).1 (state 58).2 back := enumerationEvidence_of_checked checked058
#print axioms checked058
def input059 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked059_box : PLift (checkEnumeration [] edges prune (state 59).1 (state 59).2 back input059=some []) := ⟨by decide +kernel⟩
theorem checked059 : checkEnumeration [] edges prune (state 59).1 (state 59).2 back input059=some [] := checked059_box.down
theorem evidence059 : EnumerationEvidence [] edges prune (state 59).1 (state 59).2 back := enumerationEvidence_of_checked checked059
#print axioms checked059
def input060 : List Char := encodedInput [(54,319915139653940569400381195336963813598427161910621692074911035073784876745382723174653391850187017905659364254659)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked060_box : PLift (checkEnumeration [] edges prune (state 60).1 (state 60).2 back input060=some []) := ⟨by decide +kernel⟩
theorem checked060 : checkEnumeration [] edges prune (state 60).1 (state 60).2 back input060=some [] := checked060_box.down
theorem evidence060 : EnumerationEvidence [] edges prune (state 60).1 (state 60).2 back := enumerationEvidence_of_checked checked060
#print axioms checked060
def input061 : List Char := encodedInput [(36,4216389200210263795598685303096729329106971124619855887169047239613196542915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked061_box : PLift (checkEnumeration [] edges prune (state 61).1 (state 61).2 back input061=some []) := ⟨by decide +kernel⟩
theorem checked061 : checkEnumeration [] edges prune (state 61).1 (state 61).2 back input061=some [] := checked061_box.down
theorem evidence061 : EnumerationEvidence [] edges prune (state 61).1 (state 61).2 back := enumerationEvidence_of_checked checked061
#print axioms checked061
def input062 : List Char := encodedInput [(18,49563416857152680718030014069064082371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked062_box : PLift (checkEnumeration [] edges prune (state 62).1 (state 62).2 back input062=some []) := ⟨by decide +kernel⟩
theorem checked062 : checkEnumeration [] edges prune (state 62).1 (state 62).2 back input062=some [] := checked062_box.down
theorem evidence062 : EnumerationEvidence [] edges prune (state 62).1 (state 62).2 back := enumerationEvidence_of_checked checked062
#print axioms checked062
def input063 : List Char := encodedInput [(54,319915139653940569400295639825957765183317648896541549858455680084584798317979038226814709656583465096157718225859)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked063_box : PLift (checkEnumeration [] edges prune (state 63).1 (state 63).2 back input063=some []) := ⟨by decide +kernel⟩
theorem checked063 : checkEnumeration [] edges prune (state 63).1 (state 63).2 back input063=some [] := checked063_box.down
theorem evidence063 : EnumerationEvidence [] edges prune (state 63).1 (state 63).2 back := enumerationEvidence_of_checked checked063
#print axioms checked063
def input064 : List Char := encodedInput [(54,319915139653940569400295639825957765182803885953239470578107373540418889843798133019425925857343606500134289679299)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked064_box : PLift (checkEnumeration [] edges prune (state 64).1 (state 64).2 back input064=some []) := ⟨by decide +kernel⟩
theorem checked064 : checkEnumeration [] edges prune (state 64).1 (state 64).2 back input064=some [] := checked064_box.down
theorem evidence064 : EnumerationEvidence [] edges prune (state 64).1 (state 64).2 back := enumerationEvidence_of_checked checked064
#print axioms checked064
def input065 : List Char := encodedInput [(54,319915139653940569400295639825957765183431635069171353582399923970980681111405987843996988148106698140459140408259)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked065_box : PLift (checkEnumeration [] edges prune (state 65).1 (state 65).2 back input065=some []) := ⟨by decide +kernel⟩
theorem checked065 : checkEnumeration [] edges prune (state 65).1 (state 65).2 back input065=some [] := checked065_box.down
theorem evidence065 : EnumerationEvidence [] edges prune (state 65).1 (state 65).2 back := enumerationEvidence_of_checked checked065
#print axioms checked065
end C3Terminal06G11
