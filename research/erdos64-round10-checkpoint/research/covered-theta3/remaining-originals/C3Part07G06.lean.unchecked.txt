import C3Split07
namespace C3Part07G06
open CoveredContact C3Split07
open C3Meta07 (edges)
def input048 : List Char := encodedInput [(18,44205457109871510278272092801273177027)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked048 : checkEnumeration targets edges prune (state 48).1 (state 48).2 back input048=some [] := by decide
theorem evidence048 : EnumerationEvidence targets edges prune (state 48).1 (state 48).2 back := enumerationEvidence_of_checked checked048
#print axioms checked048
def input049 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked049 : checkEnumeration targets edges prune (state 49).1 (state 49).2 back input049=some [] := by decide
theorem evidence049 : EnumerationEvidence targets edges prune (state 49).1 (state 49).2 back := enumerationEvidence_of_checked checked049
#print axioms checked049
def input050 : List Char := encodedInput [(18,44204353236632969776282712522068075459)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked050 : checkEnumeration targets edges prune (state 50).1 (state 50).2 back input050=some [] := by decide
theorem evidence050 : EnumerationEvidence targets edges prune (state 50).1 (state 50).2 back := enumerationEvidence_of_checked checked050
#print axioms checked050
def input051 : List Char := encodedInput [(18,44204369206135324754440542643397862339)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked051 : checkEnumeration targets edges prune (state 51).1 (state 51).2 back input051=some [] := by decide
theorem evidence051 : EnumerationEvidence targets edges prune (state 51).1 (state 51).2 back := enumerationEvidence_of_checked checked051
#print axioms checked051
def input052 : List Char := encodedInput [(18,44204369206135324754440542643397862339)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked052 : checkEnumeration targets edges prune (state 52).1 (state 52).2 back input052=some [] := by decide
theorem evidence052 : EnumerationEvidence targets edges prune (state 52).1 (state 52).2 back := enumerationEvidence_of_checked checked052
#print axioms checked052
def input053 : List Char := encodedInput []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked053 : checkEnumeration targets edges prune (state 53).1 (state 53).2 back input053=some [] := by decide
theorem evidence053 : EnumerationEvidence targets edges prune (state 53).1 (state 53).2 back := enumerationEvidence_of_checked checked053
#print axioms checked053
def input054 : List Char := encodedInput [(18,49563416857152625007130371411912958915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked054 : checkEnumeration targets edges prune (state 54).1 (state 54).2 back input054=some [] := by decide
theorem evidence054 : EnumerationEvidence targets edges prune (state 54).1 (state 54).2 back := enumerationEvidence_of_checked checked054
#print axioms checked054
def input055 : List Char := encodedInput [(18,49563416857152625007130371411912958915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked055 : checkEnumeration targets edges prune (state 55).1 (state 55).2 back input055=some [] := by decide
theorem evidence055 : EnumerationEvidence targets edges prune (state 55).1 (state 55).2 back := enumerationEvidence_of_checked checked055
#print axioms checked055
end C3Part07G06
