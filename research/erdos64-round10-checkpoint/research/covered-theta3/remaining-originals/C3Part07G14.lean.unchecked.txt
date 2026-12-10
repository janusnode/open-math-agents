import C3Split07
namespace C3Part07G14
open CoveredContact C3Split07
open C3Meta07 (edges)
def input112 : List Char := encodedInput [(18,49563416857159141807794532334707680195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked112 : checkEnumeration targets edges prune (state 112).1 (state 112).2 back input112=some [] := by decide
theorem evidence112 : EnumerationEvidence targets edges prune (state 112).1 (state 112).2 back := enumerationEvidence_of_checked checked112
#print axioms checked112
def input113 : List Char := encodedInput [(18,44204369206135324754440542643397862339)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked113 : checkEnumeration targets edges prune (state 113).1 (state 113).2 back input113=some [] := by decide
theorem evidence113 : EnumerationEvidence targets edges prune (state 113).1 (state 113).2 back := enumerationEvidence_of_checked checked113
#print axioms checked113
def input114 : List Char := encodedInput [(18,49563416857152625007130371411912958915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked114 : checkEnumeration targets edges prune (state 114).1 (state 114).2 back input114=some [] := by decide
theorem evidence114 : EnumerationEvidence targets edges prune (state 114).1 (state 114).2 back := enumerationEvidence_of_checked checked114
#print axioms checked114
def input115 : List Char := encodedInput [(18,49563416857152625007120238312751375299)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked115 : checkEnumeration targets edges prune (state 115).1 (state 115).2 back input115=some [] := by decide
theorem evidence115 : EnumerationEvidence targets edges prune (state 115).1 (state 115).2 back := enumerationEvidence_of_checked checked115
#print axioms checked115
def input116 : List Char := encodedInput [(18,50243607745620687427620789651195667395)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked116 : checkEnumeration targets edges prune (state 116).1 (state 116).2 back input116=some [] := by decide
theorem evidence116 : EnumerationEvidence targets edges prune (state 116).1 (state 116).2 back := enumerationEvidence_of_checked checked116
#print axioms checked116
def input117 : List Char := encodedInput [(18,44204353365495685536581442426144302019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked117 : checkEnumeration targets edges prune (state 117).1 (state 117).2 back input117=some [] := by decide
theorem evidence117 : EnumerationEvidence targets edges prune (state 117).1 (state 117).2 back := enumerationEvidence_of_checked checked117
#print axioms checked117
def input118 : List Char := encodedInput [(18,51583508765602266084528633628939019203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked118 : checkEnumeration targets edges prune (state 118).1 (state 118).2 back input118=some [] := by decide
theorem evidence118 : EnumerationEvidence targets edges prune (state 118).1 (state 118).2 back := enumerationEvidence_of_checked checked118
#print axioms checked118
def input119 : List Char := encodedInput [(18,44205464456253921944643435794967307203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked119 : checkEnumeration targets edges prune (state 119).1 (state 119).2 back input119=some [] := by decide
theorem evidence119 : EnumerationEvidence targets edges prune (state 119).1 (state 119).2 back := enumerationEvidence_of_checked checked119
#print axioms checked119
end C3Part07G14
