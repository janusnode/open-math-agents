import C3Split07Data
namespace C3Terminal07G07
open CoveredContact C3Split07
open C3Meta07 (edges)
def input056 : List Char := encodedInput []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked056_box : PLift (checkEnumeration [] edges prune (state 56).1 (state 56).2 back input056=some []) := ⟨by decide +kernel⟩
theorem checked056 : checkEnumeration [] edges prune (state 56).1 (state 56).2 back input056=some [] := checked056_box.down
theorem evidence056 : EnumerationEvidence [] edges prune (state 56).1 (state 56).2 back := enumerationEvidence_of_checked checked056
#print axioms checked056
def input057 : List Char := encodedInput [(18,49563416857152625007120238312751375299)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked057_box : PLift (checkEnumeration [] edges prune (state 57).1 (state 57).2 back input057=some []) := ⟨by decide +kernel⟩
theorem checked057 : checkEnumeration [] edges prune (state 57).1 (state 57).2 back input057=some [] := checked057_box.down
theorem evidence057 : EnumerationEvidence [] edges prune (state 57).1 (state 57).2 back := enumerationEvidence_of_checked checked057
#print axioms checked057
def input058 : List Char := encodedInput [(18,49563416857152625007120238312751375299)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked058_box : PLift (checkEnumeration [] edges prune (state 58).1 (state 58).2 back input058=some []) := ⟨by decide +kernel⟩
theorem checked058 : checkEnumeration [] edges prune (state 58).1 (state 58).2 back input058=some [] := checked058_box.down
theorem evidence058 : EnumerationEvidence [] edges prune (state 58).1 (state 58).2 back := enumerationEvidence_of_checked checked058
#print axioms checked058
def input059 : List Char := encodedInput []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked059_box : PLift (checkEnumeration [] edges prune (state 59).1 (state 59).2 back input059=some []) := ⟨by decide +kernel⟩
theorem checked059 : checkEnumeration [] edges prune (state 59).1 (state 59).2 back input059=some [] := checked059_box.down
theorem evidence059 : EnumerationEvidence [] edges prune (state 59).1 (state 59).2 back := enumerationEvidence_of_checked checked059
#print axioms checked059
def input060 : List Char := encodedInput [(18,44204369206135324754440542643397862339)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked060_box : PLift (checkEnumeration [] edges prune (state 60).1 (state 60).2 back input060=some []) := ⟨by decide +kernel⟩
theorem checked060 : checkEnumeration [] edges prune (state 60).1 (state 60).2 back input060=some [] := checked060_box.down
theorem evidence060 : EnumerationEvidence [] edges prune (state 60).1 (state 60).2 back := enumerationEvidence_of_checked checked060
#print axioms checked060
def input061 : List Char := encodedInput [(18,49563416857152678338254787472549225411)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked061_box : PLift (checkEnumeration [] edges prune (state 61).1 (state 61).2 back input061=some []) := ⟨by decide +kernel⟩
theorem checked061 : checkEnumeration [] edges prune (state 61).1 (state 61).2 back input061=some [] := checked061_box.down
theorem evidence061 : EnumerationEvidence [] edges prune (state 61).1 (state 61).2 back := enumerationEvidence_of_checked checked061
#print axioms checked061
def input062 : List Char := encodedInput [(18,49563416857152678338254787472549225411)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked062_box : PLift (checkEnumeration [] edges prune (state 62).1 (state 62).2 back input062=some []) := ⟨by decide +kernel⟩
theorem checked062 : checkEnumeration [] edges prune (state 62).1 (state 62).2 back input062=some [] := checked062_box.down
theorem evidence062 : EnumerationEvidence [] edges prune (state 62).1 (state 62).2 back := enumerationEvidence_of_checked checked062
#print axioms checked062
def input063 : List Char := encodedInput [(18,50243607745620687427620789651195667395)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked063_box : PLift (checkEnumeration [] edges prune (state 63).1 (state 63).2 back input063=some []) := ⟨by decide +kernel⟩
theorem checked063 : checkEnumeration [] edges prune (state 63).1 (state 63).2 back input063=some [] := checked063_box.down
theorem evidence063 : EnumerationEvidence [] edges prune (state 63).1 (state 63).2 back := enumerationEvidence_of_checked checked063
#print axioms checked063
end C3Terminal07G07
