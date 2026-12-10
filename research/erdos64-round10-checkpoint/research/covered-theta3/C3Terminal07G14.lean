import C3Split07Data
namespace C3Terminal07G14
open CoveredContact C3Split07
open C3Meta07 (edges)
def input112 : List Char := encodedInput [(18,49563416857159141807794532334707680195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked112_box : PLift (checkEnumeration [] edges prune (state 112).1 (state 112).2 back input112=some []) := ⟨by decide +kernel⟩
theorem checked112 : checkEnumeration [] edges prune (state 112).1 (state 112).2 back input112=some [] := checked112_box.down
theorem evidence112 : EnumerationEvidence [] edges prune (state 112).1 (state 112).2 back := enumerationEvidence_of_checked checked112
#print axioms checked112
def input113 : List Char := encodedInput [(18,44204369206135324754440542643397862339)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked113_box : PLift (checkEnumeration [] edges prune (state 113).1 (state 113).2 back input113=some []) := ⟨by decide +kernel⟩
theorem checked113 : checkEnumeration [] edges prune (state 113).1 (state 113).2 back input113=some [] := checked113_box.down
theorem evidence113 : EnumerationEvidence [] edges prune (state 113).1 (state 113).2 back := enumerationEvidence_of_checked checked113
#print axioms checked113
def input114 : List Char := encodedInput [(18,49563416857152625007130371411912958915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked114_box : PLift (checkEnumeration [] edges prune (state 114).1 (state 114).2 back input114=some []) := ⟨by decide +kernel⟩
theorem checked114 : checkEnumeration [] edges prune (state 114).1 (state 114).2 back input114=some [] := checked114_box.down
theorem evidence114 : EnumerationEvidence [] edges prune (state 114).1 (state 114).2 back := enumerationEvidence_of_checked checked114
#print axioms checked114
def input115 : List Char := encodedInput [(18,49563416857152625007120238312751375299)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked115_box : PLift (checkEnumeration [] edges prune (state 115).1 (state 115).2 back input115=some []) := ⟨by decide +kernel⟩
theorem checked115 : checkEnumeration [] edges prune (state 115).1 (state 115).2 back input115=some [] := checked115_box.down
theorem evidence115 : EnumerationEvidence [] edges prune (state 115).1 (state 115).2 back := enumerationEvidence_of_checked checked115
#print axioms checked115
def input116 : List Char := encodedInput [(18,50243607745620687427620789651195667395)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked116_box : PLift (checkEnumeration [] edges prune (state 116).1 (state 116).2 back input116=some []) := ⟨by decide +kernel⟩
theorem checked116 : checkEnumeration [] edges prune (state 116).1 (state 116).2 back input116=some [] := checked116_box.down
theorem evidence116 : EnumerationEvidence [] edges prune (state 116).1 (state 116).2 back := enumerationEvidence_of_checked checked116
#print axioms checked116
def input117 : List Char := encodedInput [(18,44204353365495685536581442426144302019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked117_box : PLift (checkEnumeration [] edges prune (state 117).1 (state 117).2 back input117=some []) := ⟨by decide +kernel⟩
theorem checked117 : checkEnumeration [] edges prune (state 117).1 (state 117).2 back input117=some [] := checked117_box.down
theorem evidence117 : EnumerationEvidence [] edges prune (state 117).1 (state 117).2 back := enumerationEvidence_of_checked checked117
#print axioms checked117
def input118 : List Char := encodedInput [(18,51583508765602266084528633628939019203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked118_box : PLift (checkEnumeration [] edges prune (state 118).1 (state 118).2 back input118=some []) := ⟨by decide +kernel⟩
theorem checked118 : checkEnumeration [] edges prune (state 118).1 (state 118).2 back input118=some [] := checked118_box.down
theorem evidence118 : EnumerationEvidence [] edges prune (state 118).1 (state 118).2 back := enumerationEvidence_of_checked checked118
#print axioms checked118
def input119 : List Char := encodedInput [(18,44205464456253921944643435794967307203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked119_box : PLift (checkEnumeration [] edges prune (state 119).1 (state 119).2 back input119=some []) := ⟨by decide +kernel⟩
theorem checked119 : checkEnumeration [] edges prune (state 119).1 (state 119).2 back input119=some [] := checked119_box.down
theorem evidence119 : EnumerationEvidence [] edges prune (state 119).1 (state 119).2 back := enumerationEvidence_of_checked checked119
#print axioms checked119
end C3Terminal07G14
