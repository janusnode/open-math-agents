import C3Split06Data
namespace C3Terminal06G09
open CoveredContact C3Split06
open C3Meta06 (edges)
def input042 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked042_box : PLift (checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some []) := ⟨by decide +kernel⟩
theorem checked042 : checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some [] := checked042_box.down
theorem evidence042 : EnumerationEvidence [] edges prune (state 42).1 (state 42).2 back := enumerationEvidence_of_checked checked042
#print axioms checked042
def input043 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked043_box : PLift (checkEnumeration [] edges prune (state 43).1 (state 43).2 back input043=some []) := ⟨by decide +kernel⟩
theorem checked043 : checkEnumeration [] edges prune (state 43).1 (state 43).2 back input043=some [] := checked043_box.down
theorem evidence043 : EnumerationEvidence [] edges prune (state 43).1 (state 43).2 back := enumerationEvidence_of_checked checked043
#print axioms checked043
def input044 : List Char := encodedInput [(18,44994849824215216677624976250248160195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked044_box : PLift (checkEnumeration [] edges prune (state 44).1 (state 44).2 back input044=some []) := ⟨by decide +kernel⟩
theorem checked044 : checkEnumeration [] edges prune (state 44).1 (state 44).2 back input044=some [] := checked044_box.down
theorem evidence044 : EnumerationEvidence [] edges prune (state 44).1 (state 44).2 back := enumerationEvidence_of_checked checked044
#print axioms checked044
def input045 : List Char := encodedInput [(36,3760491736738956016740939083541758040519610408557655905128211083157444502467)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked045_box : PLift (checkEnumeration [] edges prune (state 45).1 (state 45).2 back input045=some []) := ⟨by decide +kernel⟩
theorem checked045 : checkEnumeration [] edges prune (state 45).1 (state 45).2 back input045=some [] := checked045_box.down
theorem evidence045 : EnumerationEvidence [] edges prune (state 45).1 (state 45).2 back := enumerationEvidence_of_checked checked045
#print axioms checked045
def input046 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked046_box : PLift (checkEnumeration [] edges prune (state 46).1 (state 46).2 back input046=some []) := ⟨by decide +kernel⟩
theorem checked046 : checkEnumeration [] edges prune (state 46).1 (state 46).2 back input046=some [] := checked046_box.down
theorem evidence046 : EnumerationEvidence [] edges prune (state 46).1 (state 46).2 back := enumerationEvidence_of_checked checked046
#print axioms checked046
def input047 : List Char := encodedInput [(36,3760491736738956016740939083541758040514252448882740578607316446300819170243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked047_box : PLift (checkEnumeration [] edges prune (state 47).1 (state 47).2 back input047=some []) := ⟨by decide +kernel⟩
theorem checked047 : checkEnumeration [] edges prune (state 47).1 (state 47).2 back input047=some [] := checked047_box.down
theorem evidence047 : EnumerationEvidence [] edges prune (state 47).1 (state 47).2 back := enumerationEvidence_of_checked checked047
#print axioms checked047
def input048 : List Char := encodedInput [(18,44205457109871512658046193497881191363)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked048_box : PLift (checkEnumeration [] edges prune (state 48).1 (state 48).2 back input048=some []) := ⟨by decide +kernel⟩
theorem checked048 : checkEnumeration [] edges prune (state 48).1 (state 48).2 back input048=some [] := checked048_box.down
theorem evidence048 : EnumerationEvidence [] edges prune (state 48).1 (state 48).2 back := enumerationEvidence_of_checked checked048
#print axioms checked048
def input049 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked049_box : PLift (checkEnumeration [] edges prune (state 49).1 (state 49).2 back input049=some []) := ⟨by decide +kernel⟩
theorem checked049 : checkEnumeration [] edges prune (state 49).1 (state 49).2 back input049=some [] := checked049_box.down
theorem evidence049 : EnumerationEvidence [] edges prune (state 49).1 (state 49).2 back := enumerationEvidence_of_checked checked049
#print axioms checked049
end C3Terminal06G09
