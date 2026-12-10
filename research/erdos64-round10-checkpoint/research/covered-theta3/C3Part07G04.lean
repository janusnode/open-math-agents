import C3Split07
namespace C3Part07G04
open CoveredContact C3Split07
open C3Meta07 (edges)
def input032 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked032 : checkEnumeration targets edges prune (state 32).1 (state 32).2 back input032=some [] := by decide
theorem evidence032 : EnumerationEvidence targets edges prune (state 32).1 (state 32).2 back := enumerationEvidence_of_checked checked032
#print axioms checked032
def input033 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked033 : checkEnumeration targets edges prune (state 33).1 (state 33).2 back input033=some [] := by decide
theorem evidence033 : EnumerationEvidence targets edges prune (state 33).1 (state 33).2 back := enumerationEvidence_of_checked checked033
#print axioms checked033
def input034 : List Char := encodedInput [(18,44204353236632969776282712522068075459)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked034 : checkEnumeration targets edges prune (state 34).1 (state 34).2 back input034=some [] := by decide
theorem evidence034 : EnumerationEvidence targets edges prune (state 34).1 (state 34).2 back := enumerationEvidence_of_checked checked034
#print axioms checked034
def input035 : List Char := encodedInput [(54,319915139653940638146206139521957549431171756745595504200158998350122258574602325645468291728980121052046405936067)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked035 : checkEnumeration targets edges prune (state 35).1 (state 35).2 back input035=some [] := by decide
theorem evidence035 : EnumerationEvidence targets edges prune (state 35).1 (state 35).2 back := enumerationEvidence_of_checked checked035
#print axioms checked035
def input036 : List Char := encodedInput [(54,319915139653940569794620990052834912790477159319927708358570742218011576912303488041428516801606968680630484476867)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked036 : checkEnumeration targets edges prune (state 36).1 (state 36).2 back input036=some [] := by decide
theorem evidence036 : EnumerationEvidence targets edges prune (state 36).1 (state 36).2 back := enumerationEvidence_of_checked checked036
#print axioms checked036
def input037 : List Char := encodedInput [(18,44205465095072085693766555034855416771)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked037 : checkEnumeration targets edges prune (state 37).1 (state 37).2 back input037=some [] := by decide
theorem evidence037 : EnumerationEvidence targets edges prune (state 37).1 (state 37).2 back := enumerationEvidence_of_checked checked037
#print axioms checked037
def input038 : List Char := encodedInput [(36,3760490486892678494304247352650605490718919647910663689050175475559940498371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked038 : checkEnumeration targets edges prune (state 38).1 (state 38).2 back input038=some [] := by decide
theorem evidence038 : EnumerationEvidence targets edges prune (state 38).1 (state 38).2 back := enumerationEvidence_of_checked checked038
#print axioms checked038
def input039 : List Char := encodedInput [(18,44204353236632969776282712522068075459)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked039 : checkEnumeration targets edges prune (state 39).1 (state 39).2 back input039=some [] := by decide
theorem evidence039 : EnumerationEvidence targets edges prune (state 39).1 (state 39).2 back := enumerationEvidence_of_checked checked039
#print axioms checked039
end C3Part07G04
