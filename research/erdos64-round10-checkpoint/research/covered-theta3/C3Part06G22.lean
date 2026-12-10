import C3Split06
namespace C3Part06G22
open CoveredContact C3Split06
open C3Meta06 (edges)
def input113 : List Char := encodedInput [(54,319915139653940569400381195336963813598427161910621692074911035073784876745382723174653391850187017905659364254659)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked113 : checkEnumeration targets edges prune (state 113).1 (state 113).2 back input113=some [] := by decide
theorem evidence113 : EnumerationEvidence targets edges prune (state 113).1 (state 113).2 back := enumerationEvidence_of_checked checked113
#print axioms checked113
def input114 : List Char := encodedInput [(36,4216389200210259056239293820016387921128083071371887587881347791474026881987)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked114 : checkEnumeration targets edges prune (state 114).1 (state 114).2 back input114=some [] := by decide
theorem evidence114 : EnumerationEvidence targets edges prune (state 114).1 (state 114).2 back := enumerationEvidence_of_checked checked114
#print axioms checked114
def input115 : List Char := encodedInput [(18,49563416857152625007120220720565330883)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked115 : checkEnumeration targets edges prune (state 115).1 (state 115).2 back input115=some [] := by decide
theorem evidence115 : EnumerationEvidence targets edges prune (state 115).1 (state 115).2 back := enumerationEvidence_of_checked checked115
#print axioms checked115
def input116 : List Char := encodedInput [(36,4274253441581751143143776231677182306617962921223400523162726808246639502275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked116 : checkEnumeration targets edges prune (state 116).1 (state 116).2 back input116=some [] := by decide
theorem evidence116 : EnumerationEvidence targets edges prune (state 116).1 (state 116).2 back := enumerationEvidence_of_checked checked116
#print axioms checked116
def input117 : List Char := encodedInput [(36,3760490498279671862795469687511273832437057713834616723922868212223210955715)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked117 : checkEnumeration targets edges prune (state 117).1 (state 117).2 back input117=some [] := by decide
theorem evidence117 : EnumerationEvidence targets edges prune (state 117).1 (state 117).2 back := enumerationEvidence_of_checked checked117
#print axioms checked117
def input118 : List Char := encodedInput [(36,4388239614211554867088020118073065100044912538405679014685959852548061684675)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked118 : checkEnumeration targets edges prune (state 118).1 (state 118).2 back input118=some [] := by decide
theorem evidence118 : EnumerationEvidence targets edges prune (state 118).1 (state 118).2 back := enumerationEvidence_of_checked checked118
#print axioms checked118
def input119 : List Char := encodedInput [(36,3760585073347808652372624925924539005660368386961525179977285387235621610435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked119 : checkEnumeration targets edges prune (state 119).1 (state 119).2 back input119=some [] := by decide
theorem evidence119 : EnumerationEvidence targets edges prune (state 119).1 (state 119).2 back := enumerationEvidence_of_checked checked119
#print axioms checked119
def input120 : List Char := encodedInput [(18,44205457172253416415693566422110970819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked120 : checkEnumeration targets edges prune (state 120).1 (state 120).2 back input120=some [] := by decide
theorem evidence120 : EnumerationEvidence targets edges prune (state 120).1 (state 120).2 back := enumerationEvidence_of_checked checked120
#print axioms checked120
end C3Part06G22
