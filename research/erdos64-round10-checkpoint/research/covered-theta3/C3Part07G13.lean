import C3Split07
namespace C3Part07G13
open CoveredContact C3Split07
open C3Meta07 (edges)
def input104 : List Char := encodedInput [(18,49563416857159141807794532334707680195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked104 : checkEnumeration targets edges prune (state 104).1 (state 104).2 back input104=some [] := by decide
theorem evidence104 : EnumerationEvidence targets edges prune (state 104).1 (state 104).2 back := enumerationEvidence_of_checked checked104
#print axioms checked104
def input105 : List Char := encodedInput [(18,44205457109871510275173616257642275779)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked105 : checkEnumeration targets edges prune (state 105).1 (state 105).2 back input105=some [] := by decide
theorem evidence105 : EnumerationEvidence targets edges prune (state 105).1 (state 105).2 back := enumerationEvidence_of_checked checked105
#print axioms checked105
def input106 : List Char := encodedInput [(18,44885048397149549703200880790514492355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked106 : checkEnumeration targets edges prune (state 106).1 (state 106).2 back input106=some [] := by decide
theorem evidence106 : EnumerationEvidence targets edges prune (state 106).1 (state 106).2 back := enumerationEvidence_of_checked checked106
#print axioms checked106
def input107 : List Char := encodedInput [(18,44204369206135324754440542643397862339)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked107 : checkEnumeration targets edges prune (state 107).1 (state 107).2 back input107=some [] := by decide
theorem evidence107 : EnumerationEvidence targets edges prune (state 107).1 (state 107).2 back := enumerationEvidence_of_checked checked107
#print axioms checked107
def input108 : List Char := encodedInput [(18,49563416857159141807794532334707680195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked108 : checkEnumeration targets edges prune (state 108).1 (state 108).2 back input108=some [] := by decide
theorem evidence108 : EnumerationEvidence targets edges prune (state 108).1 (state 108).2 back := enumerationEvidence_of_checked checked108
#print axioms checked108
def input109 : List Char := encodedInput [(18,49563416857152625007130371411912958915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked109 : checkEnumeration targets edges prune (state 109).1 (state 109).2 back input109=some [] := by decide
theorem evidence109 : EnumerationEvidence targets edges prune (state 109).1 (state 109).2 back := enumerationEvidence_of_checked checked109
#print axioms checked109
def input110 : List Char := encodedInput [(18,49563416857159141807794532334707680195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked110 : checkEnumeration targets edges prune (state 110).1 (state 110).2 back input110=some [] := by decide
theorem evidence110 : EnumerationEvidence targets edges prune (state 110).1 (state 110).2 back := enumerationEvidence_of_checked checked110
#print axioms checked110
def input111 : List Char := encodedInput [(18,49563416857152625007120238312751375299)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked111 : checkEnumeration targets edges prune (state 111).1 (state 111).2 back input111=some [] := by decide
theorem evidence111 : EnumerationEvidence targets edges prune (state 111).1 (state 111).2 back := enumerationEvidence_of_checked checked111
#print axioms checked111
end C3Part07G13
