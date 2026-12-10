import C3Split01Data
namespace C3Part01G05
open CoveredContact C3Split01
open C3Meta01 (edges)
def input028 : List Char := encodedInput [(36,4216389200210762428802621667393623381394281424759202905782772908307040183235)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked028_box : PLift (checkEnumeration targets edges prune (state 28).1 (state 28).2 back input028=some []) := ⟨by decide +kernel⟩
theorem checked028 : checkEnumeration targets edges prune (state 28).1 (state 28).2 back input028=some [] := checked028_box.down
theorem evidence028 : EnumerationEvidence targets edges prune (state 28).1 (state 28).2 back := enumerationEvidence_of_checked checked028
#print axioms checked028
def input029 : List Char := encodedInput [(18,49563416857834931340959110043368432579)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked029_box : PLift (checkEnumeration targets edges prune (state 29).1 (state 29).2 back input029=some []) := ⟨by decide +kernel⟩
theorem checked029 : checkEnumeration targets edges prune (state 29).1 (state 29).2 back input029=some [] := checked029_box.down
theorem evidence029 : EnumerationEvidence targets edges prune (state 29).1 (state 29).2 back := enumerationEvidence_of_checked checked029
#print axioms checked029
def input030 : List Char := encodedInput [(18,49563416857152625155856019378932556739)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked030_box : PLift (checkEnumeration targets edges prune (state 30).1 (state 30).2 back input030=some []) := ⟨by decide +kernel⟩
theorem checked030 : checkEnumeration targets edges prune (state 30).1 (state 30).2 back input030=some [] := checked030_box.down
theorem evidence030 : EnumerationEvidence targets edges prune (state 30).1 (state 30).2 back := enumerationEvidence_of_checked checked030
#print axioms checked030
def input031 : List Char := encodedInput [(18,49563416857152625155856019378932556739)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked031_box : PLift (checkEnumeration targets edges prune (state 31).1 (state 31).2 back input031=some []) := ⟨by decide +kernel⟩
theorem checked031 : checkEnumeration targets edges prune (state 31).1 (state 31).2 back input031=some [] := checked031_box.down
theorem evidence031 : EnumerationEvidence targets edges prune (state 31).1 (state 31).2 back := enumerationEvidence_of_checked checked031
#print axioms checked031
def input032 : List Char := encodedInput [(36,3760584398503556397641606676604758766986423365224622083845065260589606790083)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked032_box : PLift (checkEnumeration targets edges prune (state 32).1 (state 32).2 back input032=some []) := ⟨by decide +kernel⟩
theorem checked032 : checkEnumeration targets edges prune (state 32).1 (state 32).2 back input032=some [] := checked032_box.down
theorem evidence032 : EnumerationEvidence targets edges prune (state 32).1 (state 32).2 back := enumerationEvidence_of_checked checked032
#print axioms checked032
def input033 : List Char := encodedInput [(18,51583507168559421403054281952890479555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked033_box : PLift (checkEnumeration targets edges prune (state 33).1 (state 33).2 back input033=some []) := ⟨by decide +kernel⟩
theorem checked033 : checkEnumeration targets edges prune (state 33).1 (state 33).2 back input033=some [] := checked033_box.down
theorem evidence033 : EnumerationEvidence targets edges prune (state 33).1 (state 33).2 back := enumerationEvidence_of_checked checked033
#print axioms checked033
def input034 : List Char := encodedInput [(54,319915140032185979099967409661739177909249405295690944188106892206387841053936936180265959051477083335223063356355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked034_box : PLift (checkEnumeration targets edges prune (state 34).1 (state 34).2 back input034=some []) := ⟨by decide +kernel⟩
theorem checked034 : checkEnumeration targets edges prune (state 34).1 (state 34).2 back input034=some [] := checked034_box.down
theorem evidence034 : EnumerationEvidence targets edges prune (state 34).1 (state 34).2 back := enumerationEvidence_of_checked checked034
#print axioms checked034
def input035 : List Char := encodedInput [(36,3760584398478655486463816373847459664938381311821553555974505356847462753219)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked035_box : PLift (checkEnumeration targets edges prune (state 35).1 (state 35).2 back input035=some []) := ⟨by decide +kernel⟩
theorem checked035 : checkEnumeration targets edges prune (state 35).1 (state 35).2 back input035=some [] := checked035_box.down
theorem evidence035 : EnumerationEvidence targets edges prune (state 35).1 (state 35).2 back := enumerationEvidence_of_checked checked035
#print axioms checked035
end C3Part01G05
