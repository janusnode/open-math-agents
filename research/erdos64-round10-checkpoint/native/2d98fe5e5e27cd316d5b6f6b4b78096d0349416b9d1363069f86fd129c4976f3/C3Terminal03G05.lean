import C3Split03Data
namespace C3Terminal03G05
open CoveredContact C3Split03
open C3Meta03 (edges)
def input040 : List Char := encodedInput [(18,44204369844953468275474182101390861251)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked040_box : PLift (checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some []) := ⟨by decide +kernel⟩
theorem checked040 : checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some [] := checked040_box.down
theorem evidence040 : EnumerationEvidence [] edges prune (state 40).1 (state 40).2 back := enumerationEvidence_of_checked checked040
#print axioms checked040
def input041 : List Char := encodedInput [(18,49563416857152668837892461934490166211)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked041_box : PLift (checkEnumeration [] edges prune (state 41).1 (state 41).2 back input041=some []) := ⟨by decide +kernel⟩
theorem checked041 : checkEnumeration [] edges prune (state 41).1 (state 41).2 back input041=some [] := checked041_box.down
theorem evidence041 : EnumerationEvidence [] edges prune (state 41).1 (state 41).2 back := enumerationEvidence_of_checked checked041
#print axioms checked041
def input042 : List Char := encodedInput [(18,49563416857152625156002495390271939523)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked042_box : PLift (checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some []) := ⟨by decide +kernel⟩
theorem checked042 : checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some [] := checked042_box.down
theorem evidence042 : EnumerationEvidence [] edges prune (state 42).1 (state 42).2 back := enumerationEvidence_of_checked checked042
#print axioms checked042
def input043 : List Char := encodedInput [(18,49563416857152666262754897333708399555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked043_box : PLift (checkEnumeration [] edges prune (state 43).1 (state 43).2 back input043=some []) := ⟨by decide +kernel⟩
theorem checked043 : checkEnumeration [] edges prune (state 43).1 (state 43).2 back input043=some [] := checked043_box.down
theorem evidence043 : EnumerationEvidence [] edges prune (state 43).1 (state 43).2 back := enumerationEvidence_of_checked checked043
#print axioms checked043
def input044 : List Char := encodedInput [(18,49563416857152666262754897333708399555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked044_box : PLift (checkEnumeration [] edges prune (state 44).1 (state 44).2 back input044=some []) := ⟨by decide +kernel⟩
theorem checked044 : checkEnumeration [] edges prune (state 44).1 (state 44).2 back input044=some [] := checked044_box.down
theorem evidence044 : EnumerationEvidence [] edges prune (state 44).1 (state 44).2 back := enumerationEvidence_of_checked checked044
#print axioms checked044
def input045 : List Char := encodedInput [(18,49563416857152666262754897333708399555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked045_box : PLift (checkEnumeration [] edges prune (state 45).1 (state 45).2 back input045=some []) := ⟨by decide +kernel⟩
theorem checked045 : checkEnumeration [] edges prune (state 45).1 (state 45).2 back input045=some [] := checked045_box.down
theorem evidence045 : EnumerationEvidence [] edges prune (state 45).1 (state 45).2 back := enumerationEvidence_of_checked checked045
#print axioms checked045
def input046 : List Char := encodedInput [(18,44204369844953468275474182101390861251)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked046_box : PLift (checkEnumeration [] edges prune (state 46).1 (state 46).2 back input046=some []) := ⟨by decide +kernel⟩
theorem checked046 : checkEnumeration [] edges prune (state 46).1 (state 46).2 back input046=some [] := checked046_box.down
theorem evidence046 : EnumerationEvidence [] edges prune (state 46).1 (state 46).2 back := enumerationEvidence_of_checked checked046
#print axioms checked046
def input047 : List Char := encodedInput [(18,44885035455724379013835486995069854659)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked047_box : PLift (checkEnumeration [] edges prune (state 47).1 (state 47).2 back input047=some []) := ⟨by decide +kernel⟩
theorem checked047 : checkEnumeration [] edges prune (state 47).1 (state 47).2 back input047=some [] := checked047_box.down
theorem evidence047 : EnumerationEvidence [] edges prune (state 47).1 (state 47).2 back := enumerationEvidence_of_checked checked047
#print axioms checked047
end C3Terminal03G05
