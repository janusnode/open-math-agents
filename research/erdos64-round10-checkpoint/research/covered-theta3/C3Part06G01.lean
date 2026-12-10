import C3Split06
namespace C3Part06G01
open CoveredContact C3Split06
open C3Meta06 (edges)
def input001 : List Char := encodedInput [(18,44205457172253416415693566422110970819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked001 : checkEnumeration targets edges prune (state 1).1 (state 1).2 back input001=some [] := by decide
theorem evidence001 : EnumerationEvidence targets edges prune (state 1).1 (state 1).2 back := enumerationEvidence_of_checked checked001
#print axioms checked001
def input002 : List Char := encodedInput [(64,566624347527458707762460881247346785048930479526335043572272155714012768542836602423311634268415174006798235922607917564853600461267907),(8,37443478620647650)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked002 : checkEnumeration targets edges prune (state 2).1 (state 2).2 back input002=some [] := by decide
theorem evidence002 : EnumerationEvidence targets edges prune (state 2).1 (state 2).2 back := enumerationEvidence_of_checked checked002
#print axioms checked002
def input003 : List Char := encodedInput [(18,44205457109876197245597200185933177795)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked003 : checkEnumeration targets edges prune (state 3).1 (state 3).2 back input003=some [] := by decide
theorem evidence003 : EnumerationEvidence targets edges prune (state 3).1 (state 3).2 back := enumerationEvidence_of_checked checked003
#print axioms checked003
def input004 : List Char := encodedInput [(18,44205457109871512658046193497881191363)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked004 : checkEnumeration targets edges prune (state 4).1 (state 4).2 back input004=some [] := by decide
theorem evidence004 : EnumerationEvidence targets edges prune (state 4).1 (state 4).2 back := enumerationEvidence_of_checked checked004
#print axioms checked004
def input005 : List Char := encodedInput [(54,319907257241040639919837637108393551378872943091696779889027776198445089720631531946858117562866422938118979855299)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked005 : checkEnumeration targets edges prune (state 5).1 (state 5).2 back input005=some [] := by decide
theorem evidence005 : EnumerationEvidence targets edges prune (state 5).1 (state 5).2 back := enumerationEvidence_of_checked checked005
#print axioms checked005
def input006 : List Char := encodedInput [(36,4388239478350147237711227493158732189656408399010724300528146362293231051715)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked006 : checkEnumeration targets edges prune (state 6).1 (state 6).2 back input006=some [] := by decide
theorem evidence006 : EnumerationEvidence targets edges prune (state 6).1 (state 6).2 back := enumerationEvidence_of_checked checked006
#print axioms checked006
def input007 : List Char := encodedInput [(54,319915139652696144294963182766535384717797704583473199556798607180200984590942968249170696495830199764224372908995)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked007 : checkEnumeration targets edges prune (state 7).1 (state 7).2 back input007=some [] := by decide
theorem evidence007 : EnumerationEvidence targets edges prune (state 7).1 (state 7).2 back := enumerationEvidence_of_checked checked007
#print axioms checked007
def input008 : List Char := encodedInput [(54,319915139652662241908729046081707610933277381452309826909984786157848050739944713369357675978090226170669308847043)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked008 : checkEnumeration targets edges prune (state 8).1 (state 8).2 back input008=some [] := by decide
theorem evidence008 : EnumerationEvidence targets edges prune (state 8).1 (state 8).2 back := enumerationEvidence_of_checked checked008
#print axioms checked008
end C3Part06G01
