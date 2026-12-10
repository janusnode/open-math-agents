import C3Split02Data
namespace C3Part02G04
open CoveredContact C3Split02
open C3Meta02 (edges)
def input032 : List Char := encodedInput [(18,51583507168559417833393130907978458051)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked032_box : PLift (checkEnumeration targets edges prune (state 32).1 (state 32).2 back input032=some []) := ⟨by decide +kernel⟩
theorem checked032 : checkEnumeration targets edges prune (state 32).1 (state 32).2 back input032=some [] := checked032_box.down
theorem evidence032 : EnumerationEvidence targets edges prune (state 32).1 (state 32).2 back := enumerationEvidence_of_checked checked032
#print axioms checked032
def input033 : List Char := encodedInput [(18,51583507168559417833393130907978458051)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked033_box : PLift (checkEnumeration targets edges prune (state 33).1 (state 33).2 back input033=some []) := ⟨by decide +kernel⟩
theorem checked033 : checkEnumeration targets edges prune (state 33).1 (state 33).2 back input033=some [] := checked033_box.down
theorem evidence033 : EnumerationEvidence targets edges prune (state 33).1 (state 33).2 back := enumerationEvidence_of_checked checked033
#print axioms checked033
def input034 : List Char := encodedInput [(18,44205457154827486076496466230060524483)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked034_box : PLift (checkEnumeration targets edges prune (state 34).1 (state 34).2 back input034=some []) := ⟨by decide +kernel⟩
theorem checked034 : checkEnumeration targets edges prune (state 34).1 (state 34).2 back input034=some [] := checked034_box.down
theorem evidence034 : EnumerationEvidence targets edges prune (state 34).1 (state 34).2 back := enumerationEvidence_of_checked checked034
#print axioms checked034
def input035 : List Char := encodedInput [(18,44205457154827486076496466230060524483)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked035_box : PLift (checkEnumeration targets edges prune (state 35).1 (state 35).2 back input035=some []) := ⟨by decide +kernel⟩
theorem checked035 : checkEnumeration targets edges prune (state 35).1 (state 35).2 back input035=some [] := checked035_box.down
theorem evidence035 : EnumerationEvidence targets edges prune (state 35).1 (state 35).2 back := enumerationEvidence_of_checked checked035
#print axioms checked035
def input036 : List Char := encodedInput [(18,49563416857152667629266387463201104835)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked036_box : PLift (checkEnumeration targets edges prune (state 36).1 (state 36).2 back input036=some []) := ⟨by decide +kernel⟩
theorem checked036 : checkEnumeration targets edges prune (state 36).1 (state 36).2 back input036=some [] := checked036_box.down
theorem evidence036 : EnumerationEvidence targets edges prune (state 36).1 (state 36).2 back := enumerationEvidence_of_checked checked036
#print axioms checked036
def input037 : List Char := encodedInput [(18,44205457154827523855428329187222234051)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked037_box : PLift (checkEnumeration targets edges prune (state 37).1 (state 37).2 back input037=some []) := ⟨by decide +kernel⟩
theorem checked037 : checkEnumeration targets edges prune (state 37).1 (state 37).2 back input037=some [] := checked037_box.down
theorem evidence037 : EnumerationEvidence targets edges prune (state 37).1 (state 37).2 back := enumerationEvidence_of_checked checked037
#print axioms checked037
def input038 : List Char := encodedInput [(64,406166503185408469885033694580830387765936702316678265238382177402066478747397374971984318426124947557288755073513122455339226249304526),(64,583805252955124695096506502560677678853880775329098963195386373390885047535063617516199912734744814451511852713377195154697867559461168),(24,194417656415543903681411033404860232288349696878949)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked038_box : PLift (checkEnumeration targets edges prune (state 38).1 (state 38).2 back input038=some []) := ⟨by decide +kernel⟩
theorem checked038 : checkEnumeration targets edges prune (state 38).1 (state 38).2 back input038=some [] := checked038_box.down
theorem evidence038 : EnumerationEvidence targets edges prune (state 38).1 (state 38).2 back := enumerationEvidence_of_checked checked038
#print axioms checked038
def input039 : List Char := encodedInput [(18,44204369525545481989936648239136383939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked039_box : PLift (checkEnumeration targets edges prune (state 39).1 (state 39).2 back input039=some []) := ⟨by decide +kernel⟩
theorem checked039 : checkEnumeration targets edges prune (state 39).1 (state 39).2 back input039=some [] := checked039_box.down
theorem evidence039 : EnumerationEvidence targets edges prune (state 39).1 (state 39).2 back := enumerationEvidence_of_checked checked039
#print axioms checked039
end C3Part02G04
