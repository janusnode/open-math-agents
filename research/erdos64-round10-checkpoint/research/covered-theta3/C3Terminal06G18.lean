import C3Split06Data
namespace C3Terminal06G18
open CoveredContact C3Split06
open C3Meta06 (edges)
def input092 : List Char := encodedInput [(18,49563416857152625007131507035625759683)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked092_box : PLift (checkEnumeration [] edges prune (state 92).1 (state 92).2 back input092=some []) := ⟨by decide +kernel⟩
theorem checked092 : checkEnumeration [] edges prune (state 92).1 (state 92).2 back input092=some [] := checked092_box.down
theorem evidence092 : EnumerationEvidence [] edges prune (state 92).1 (state 92).2 back := enumerationEvidence_of_checked checked092
#print axioms checked092
def input093 : List Char := encodedInput [(36,4216389200210839858372277541340247142292270816700969387321242590299655250883)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked093_box : PLift (checkEnumeration [] edges prune (state 93).1 (state 93).2 back input093=some []) := ⟨by decide +kernel⟩
theorem checked093 : checkEnumeration [] edges prune (state 93).1 (state 93).2 back input093=some [] := checked093_box.down
theorem evidence093 : EnumerationEvidence [] edges prune (state 93).1 (state 93).2 back := enumerationEvidence_of_checked checked093
#print axioms checked093
def input094 : List Char := encodedInput [(18,49563416857152625007131507035625759683)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked094_box : PLift (checkEnumeration [] edges prune (state 94).1 (state 94).2 back input094=some []) := ⟨by decide +kernel⟩
theorem checked094 : checkEnumeration [] edges prune (state 94).1 (state 94).2 back input094=some [] := checked094_box.down
theorem evidence094 : EnumerationEvidence [] edges prune (state 94).1 (state 94).2 back := enumerationEvidence_of_checked checked094
#print axioms checked094
def input095 : List Char := encodedInput [(18,44205457177246582282156888570941154243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked095_box : PLift (checkEnumeration [] edges prune (state 95).1 (state 95).2 back input095=some []) := ⟨by decide +kernel⟩
theorem checked095 : checkEnumeration [] edges prune (state 95).1 (state 95).2 back input095=some [] := checked095_box.down
theorem evidence095 : EnumerationEvidence [] edges prune (state 95).1 (state 95).2 back := enumerationEvidence_of_checked checked095
#print axioms checked095
def input096 : List Char := encodedInput [(54,319907257241040639900457276829547250754114950812170532127557687958530484398194863196913102675442717823275532821443)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked096_box : PLift (checkEnumeration [] edges prune (state 96).1 (state 96).2 back input096=some []) := ⟨by decide +kernel⟩
theorem checked096 : checkEnumeration [] edges prune (state 96).1 (state 96).2 back input096=some [] := checked096_box.down
theorem evidence096 : EnumerationEvidence [] edges prune (state 96).1 (state 96).2 back := enumerationEvidence_of_checked checked096
#print axioms checked096
def input097 : List Char := encodedInput [(18,44205457177246582282156888570941154243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked097_box : PLift (checkEnumeration [] edges prune (state 97).1 (state 97).2 back input097=some []) := ⟨by decide +kernel⟩
theorem checked097 : checkEnumeration [] edges prune (state 97).1 (state 97).2 back input097=some [] := checked097_box.down
theorem evidence097 : EnumerationEvidence [] edges prune (state 97).1 (state 97).2 back := enumerationEvidence_of_checked checked097
#print axioms checked097
def input098 : List Char := encodedInput [(18,44885049030974849817315581538866095043)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked098_box : PLift (checkEnumeration [] edges prune (state 98).1 (state 98).2 back input098=some []) := ⟨by decide +kernel⟩
theorem checked098 : checkEnumeration [] edges prune (state 98).1 (state 98).2 back input098=some [] := checked098_box.down
theorem evidence098 : EnumerationEvidence [] edges prune (state 98).1 (state 98).2 back := enumerationEvidence_of_checked checked098
#print axioms checked098
def input099 : List Char := encodedInput [(54,319915139653940655367601616634295088741034262737609454097909448960700079577722975069163752100180731778128126157763)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked099_box : PLift (checkEnumeration [] edges prune (state 99).1 (state 99).2 back input099=some []) := ⟨by decide +kernel⟩
theorem checked099 : checkEnumeration [] edges prune (state 99).1 (state 99).2 back input099=some [] := checked099_box.down
theorem evidence099 : EnumerationEvidence [] edges prune (state 99).1 (state 99).2 back := enumerationEvidence_of_checked checked099
#print axioms checked099
end C3Terminal06G18
