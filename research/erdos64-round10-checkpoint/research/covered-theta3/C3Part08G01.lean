import C3Split08
namespace C3Part08G01
open CoveredContact C3Split08
open C3Meta08 (edges)
def input001 : List Char := encodedInput [(18,44205457172253416415693566422110970819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked001 : checkEnumeration targets edges prune (state 1).1 (state 1).2 back input001=some [] := by decide
theorem evidence001 : EnumerationEvidence targets edges prune (state 1).1 (state 1).2 back := enumerationEvidence_of_checked checked001
#print axioms checked001
def input002 : List Char := encodedInput [(54,319915139653940689957303128041906350507263108602763460211153971451740831011235859224043363750448724762467190449091)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked002 : checkEnumeration targets edges prune (state 2).1 (state 2).2 back input002=some [] := by decide
theorem evidence002 : EnumerationEvidence targets edges prune (state 2).1 (state 2).2 back := enumerationEvidence_of_checked checked002
#print axioms checked002
def input003 : List Char := encodedInput [(18,44205457109876197245588689965934191555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked003 : checkEnumeration targets edges prune (state 3).1 (state 3).2 back input003=some [] := by decide
theorem evidence003 : EnumerationEvidence targets edges prune (state 3).1 (state 3).2 back := enumerationEvidence_of_checked checked003
#print axioms checked003
def input004 : List Char := encodedInput [(18,44205457109871512658037683277882205123)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked004 : checkEnumeration targets edges prune (state 4).1 (state 4).2 back input004=some [] := by decide
theorem evidence004 : EnumerationEvidence targets edges prune (state 4).1 (state 4).2 back := enumerationEvidence_of_checked checked004
#print axioms checked004
def input005 : List Char := encodedInput [(54,319907257241040639919837159678086597983696474060566539792534921431389190405568205597324579735859408057237402035139)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked005 : checkEnumeration targets edges prune (state 5).1 (state 5).2 back input005=some [] := by decide
theorem evidence005 : EnumerationEvidence targets edges prune (state 5).1 (state 5).2 back := enumerationEvidence_of_checked checked005
#print axioms checked005
def input006 : List Char := encodedInput [(54,319915139652696144294901594256938396740033182045862697263959842721035172813545579812953513285763542358033871676355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked006 : checkEnumeration targets edges prune (state 6).1 (state 6).2 back input006=some [] := by decide
theorem evidence006 : EnumerationEvidence targets edges prune (state 6).1 (state 6).2 back := enumerationEvidence_of_checked checked006
#print axioms checked006
def input007 : List Char := encodedInput [(54,319915139652662241908667457572110622955512858914699324617146021698682238962547324933140492768023568764478807614403)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked007 : checkEnumeration targets edges prune (state 7).1 (state 7).2 back input007=some [] := by decide
theorem evidence007 : EnumerationEvidence targets edges prune (state 7).1 (state 7).2 back := enumerationEvidence_of_checked checked007
#print axioms checked007
def input008 : List Char := encodedInput [(18,44205465095069667842127325776506004419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked008 : checkEnumeration targets edges prune (state 8).1 (state 8).2 back input008=some [] := by decide
theorem evidence008 : EnumerationEvidence targets edges prune (state 8).1 (state 8).2 back := enumerationEvidence_of_checked checked008
#print axioms checked008
end C3Part08G01
