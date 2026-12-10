import C3Split06Data
namespace C3Terminal06G22
open CoveredContact C3Split06
open C3Meta06 (edges)
def input113 : List Char := encodedInput [(54,319915139653940569400381195336963813598427161910621692074911035073784876745382723174653391850187017905659364254659)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked113_box : PLift (checkEnumeration [] edges prune (state 113).1 (state 113).2 back input113=some []) := ⟨by decide +kernel⟩
theorem checked113 : checkEnumeration [] edges prune (state 113).1 (state 113).2 back input113=some [] := checked113_box.down
theorem evidence113 : EnumerationEvidence [] edges prune (state 113).1 (state 113).2 back := enumerationEvidence_of_checked checked113
#print axioms checked113
def input114 : List Char := encodedInput [(36,4216389200210259056239293820016387921128083071371887587881347791474026881987)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked114_box : PLift (checkEnumeration [] edges prune (state 114).1 (state 114).2 back input114=some []) := ⟨by decide +kernel⟩
theorem checked114 : checkEnumeration [] edges prune (state 114).1 (state 114).2 back input114=some [] := checked114_box.down
theorem evidence114 : EnumerationEvidence [] edges prune (state 114).1 (state 114).2 back := enumerationEvidence_of_checked checked114
#print axioms checked114
def input115 : List Char := encodedInput [(18,49563416857152625007120220720565330883)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked115_box : PLift (checkEnumeration [] edges prune (state 115).1 (state 115).2 back input115=some []) := ⟨by decide +kernel⟩
theorem checked115 : checkEnumeration [] edges prune (state 115).1 (state 115).2 back input115=some [] := checked115_box.down
theorem evidence115 : EnumerationEvidence [] edges prune (state 115).1 (state 115).2 back := enumerationEvidence_of_checked checked115
#print axioms checked115
def input116 : List Char := encodedInput [(36,4274253441581751143143776231677182306617962921223400523162726808246639502275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked116_box : PLift (checkEnumeration [] edges prune (state 116).1 (state 116).2 back input116=some []) := ⟨by decide +kernel⟩
theorem checked116 : checkEnumeration [] edges prune (state 116).1 (state 116).2 back input116=some [] := checked116_box.down
theorem evidence116 : EnumerationEvidence [] edges prune (state 116).1 (state 116).2 back := enumerationEvidence_of_checked checked116
#print axioms checked116
def input117 : List Char := encodedInput [(36,3760490498279671862795469687511273832437057713834616723922868212223210955715)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked117_box : PLift (checkEnumeration [] edges prune (state 117).1 (state 117).2 back input117=some []) := ⟨by decide +kernel⟩
theorem checked117 : checkEnumeration [] edges prune (state 117).1 (state 117).2 back input117=some [] := checked117_box.down
theorem evidence117 : EnumerationEvidence [] edges prune (state 117).1 (state 117).2 back := enumerationEvidence_of_checked checked117
#print axioms checked117
def input118 : List Char := encodedInput [(36,4388239614211554867088020118073065100044912538405679014685959852548061684675)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked118_box : PLift (checkEnumeration [] edges prune (state 118).1 (state 118).2 back input118=some []) := ⟨by decide +kernel⟩
theorem checked118 : checkEnumeration [] edges prune (state 118).1 (state 118).2 back input118=some [] := checked118_box.down
theorem evidence118 : EnumerationEvidence [] edges prune (state 118).1 (state 118).2 back := enumerationEvidence_of_checked checked118
#print axioms checked118
def input119 : List Char := encodedInput [(36,3760585073347808652372624925924539005660368386961525179977285387235621610435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked119_box : PLift (checkEnumeration [] edges prune (state 119).1 (state 119).2 back input119=some []) := ⟨by decide +kernel⟩
theorem checked119 : checkEnumeration [] edges prune (state 119).1 (state 119).2 back input119=some [] := checked119_box.down
theorem evidence119 : EnumerationEvidence [] edges prune (state 119).1 (state 119).2 back := enumerationEvidence_of_checked checked119
#print axioms checked119
def input120 : List Char := encodedInput [(18,44205457172253416415693566422110970819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked120_box : PLift (checkEnumeration [] edges prune (state 120).1 (state 120).2 back input120=some []) := ⟨by decide +kernel⟩
theorem checked120 : checkEnumeration [] edges prune (state 120).1 (state 120).2 back input120=some [] := checked120_box.down
theorem evidence120 : EnumerationEvidence [] edges prune (state 120).1 (state 120).2 back := enumerationEvidence_of_checked checked120
#print axioms checked120
end C3Terminal06G22
