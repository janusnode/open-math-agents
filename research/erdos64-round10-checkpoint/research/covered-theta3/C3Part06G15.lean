import C3Split06
namespace C3Part06G15
open CoveredContact C3Split06
open C3Meta06 (edges)
def input078 : List Char := encodedInput [(18,44205465095069667842127325776506004419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked078 : checkEnumeration targets edges prune (state 78).1 (state 78).2 back input078=some [] := by decide
theorem evidence078 : EnumerationEvidence targets edges prune (state 78).1 (state 78).2 back := enumerationEvidence_of_checked checked078
#print axioms checked078
def input079 : List Char := encodedInput [(36,4216389200210839858372277541340247142292270816700969387321242590299655250883)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked079 : checkEnumeration targets edges prune (state 79).1 (state 79).2 back input079=some [] := by decide
theorem evidence079 : EnumerationEvidence targets edges prune (state 79).1 (state 79).2 back := enumerationEvidence_of_checked checked079
#print axioms checked079
def input080 : List Char := encodedInput [(18,44205465095069667842127325776506004419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked080 : checkEnumeration targets edges prune (state 80).1 (state 80).2 back input080=some [] := by decide
theorem evidence080 : EnumerationEvidence targets edges prune (state 80).1 (state 80).2 back := enumerationEvidence_of_checked checked080
#print axioms checked080
def input081 : List Char := encodedInput [(36,3760491736738956016612209458109023376412151298529753143510253593585961935811)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked081 : checkEnumeration targets edges prune (state 81).1 (state 81).2 back input081=some [] := by decide
theorem evidence081 : EnumerationEvidence targets edges prune (state 81).1 (state 81).2 back := enumerationEvidence_of_checked checked081
#print axioms checked081
def input082 : List Char := encodedInput [(18,44205457109875890235870942634584056771)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked082 : checkEnumeration targets edges prune (state 82).1 (state 82).2 back input082=some [] := by decide
theorem evidence082 : EnumerationEvidence targets edges prune (state 82).1 (state 82).2 back := enumerationEvidence_of_checked checked082
#print axioms checked082
def input083 : List Char := encodedInput [(64,644747088829006787245942279299761033028883428237206882387010025633391798339558313263240507097154889384537978283447671194219830456361923),(8,37443478620498032)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked083 : checkEnumeration targets edges prune (state 83).1 (state 83).2 back input083=some [] := by decide
theorem evidence083 : EnumerationEvidence targets edges prune (state 83).1 (state 83).2 back := enumerationEvidence_of_checked checked083
#print axioms checked083
def input084 : List Char := encodedInput [(18,51583507168559399046176925369217344451)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked084 : checkEnumeration targets edges prune (state 84).1 (state 84).2 back input084=some [] := by decide
theorem evidence084 : EnumerationEvidence targets edges prune (state 84).1 (state 84).2 back := enumerationEvidence_of_checked checked084
#print axioms checked084
def input085 : List Char := encodedInput [(54,319907257241040639900457276829547250754114950812170532127557687958530484398194863196913102675442717823275532821443)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked085 : checkEnumeration targets edges prune (state 85).1 (state 85).2 back input085=some [] := by decide
theorem evidence085 : EnumerationEvidence targets edges prune (state 85).1 (state 85).2 back := enumerationEvidence_of_checked checked085
#print axioms checked085
end C3Part06G15
