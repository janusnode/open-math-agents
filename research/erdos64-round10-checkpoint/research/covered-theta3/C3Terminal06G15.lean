import C3Split06Data
namespace C3Terminal06G15
open CoveredContact C3Split06
open C3Meta06 (edges)
def input078 : List Char := encodedInput [(18,44205465095069667842127325776506004419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked078_box : PLift (checkEnumeration [] edges prune (state 78).1 (state 78).2 back input078=some []) := ⟨by decide +kernel⟩
theorem checked078 : checkEnumeration [] edges prune (state 78).1 (state 78).2 back input078=some [] := checked078_box.down
theorem evidence078 : EnumerationEvidence [] edges prune (state 78).1 (state 78).2 back := enumerationEvidence_of_checked checked078
#print axioms checked078
def input079 : List Char := encodedInput [(36,4216389200210839858372277541340247142292270816700969387321242590299655250883)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked079_box : PLift (checkEnumeration [] edges prune (state 79).1 (state 79).2 back input079=some []) := ⟨by decide +kernel⟩
theorem checked079 : checkEnumeration [] edges prune (state 79).1 (state 79).2 back input079=some [] := checked079_box.down
theorem evidence079 : EnumerationEvidence [] edges prune (state 79).1 (state 79).2 back := enumerationEvidence_of_checked checked079
#print axioms checked079
def input080 : List Char := encodedInput [(18,44205465095069667842127325776506004419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked080_box : PLift (checkEnumeration [] edges prune (state 80).1 (state 80).2 back input080=some []) := ⟨by decide +kernel⟩
theorem checked080 : checkEnumeration [] edges prune (state 80).1 (state 80).2 back input080=some [] := checked080_box.down
theorem evidence080 : EnumerationEvidence [] edges prune (state 80).1 (state 80).2 back := enumerationEvidence_of_checked checked080
#print axioms checked080
def input081 : List Char := encodedInput [(36,3760491736738956016612209458109023376412151298529753143510253593585961935811)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked081_box : PLift (checkEnumeration [] edges prune (state 81).1 (state 81).2 back input081=some []) := ⟨by decide +kernel⟩
theorem checked081 : checkEnumeration [] edges prune (state 81).1 (state 81).2 back input081=some [] := checked081_box.down
theorem evidence081 : EnumerationEvidence [] edges prune (state 81).1 (state 81).2 back := enumerationEvidence_of_checked checked081
#print axioms checked081
def input082 : List Char := encodedInput [(18,44205457109875890235870942634584056771)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked082_box : PLift (checkEnumeration [] edges prune (state 82).1 (state 82).2 back input082=some []) := ⟨by decide +kernel⟩
theorem checked082 : checkEnumeration [] edges prune (state 82).1 (state 82).2 back input082=some [] := checked082_box.down
theorem evidence082 : EnumerationEvidence [] edges prune (state 82).1 (state 82).2 back := enumerationEvidence_of_checked checked082
#print axioms checked082
def input083 : List Char := encodedInput [(64,644747088829006787245942279299761033028883428237206882387010025633391798339558313263240507097154889384537978283447671194219830456361923),(8,37443478620498032)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked083_box : PLift (checkEnumeration [] edges prune (state 83).1 (state 83).2 back input083=some []) := ⟨by decide +kernel⟩
theorem checked083 : checkEnumeration [] edges prune (state 83).1 (state 83).2 back input083=some [] := checked083_box.down
theorem evidence083 : EnumerationEvidence [] edges prune (state 83).1 (state 83).2 back := enumerationEvidence_of_checked checked083
#print axioms checked083
def input084 : List Char := encodedInput [(18,51583507168559399046176925369217344451)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked084_box : PLift (checkEnumeration [] edges prune (state 84).1 (state 84).2 back input084=some []) := ⟨by decide +kernel⟩
theorem checked084 : checkEnumeration [] edges prune (state 84).1 (state 84).2 back input084=some [] := checked084_box.down
theorem evidence084 : EnumerationEvidence [] edges prune (state 84).1 (state 84).2 back := enumerationEvidence_of_checked checked084
#print axioms checked084
def input085 : List Char := encodedInput [(54,319907257241040639900457276829547250754114950812170532127557687958530484398194863196913102675442717823275532821443)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked085_box : PLift (checkEnumeration [] edges prune (state 85).1 (state 85).2 back input085=some []) := ⟨by decide +kernel⟩
theorem checked085 : checkEnumeration [] edges prune (state 85).1 (state 85).2 back input085=some [] := checked085_box.down
theorem evidence085 : EnumerationEvidence [] edges prune (state 85).1 (state 85).2 back := enumerationEvidence_of_checked checked085
#print axioms checked085
end C3Terminal06G15
