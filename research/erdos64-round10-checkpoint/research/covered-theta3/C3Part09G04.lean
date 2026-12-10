import C3Split09
namespace C3Part09G04
open CoveredContact C3Split09
open C3Meta09 (edges)
def input032 : List Char := encodedInput [(64,566941529289291174135729705577715336817558531043168968906931076704167378243838414664983523370759201775679801722380493437934782523386819),(24,194412802028884114806802326333300813208171553108708)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked032 : checkEnumeration targets edges prune (state 32).1 (state 32).2 back input032=some [] := by decide
theorem evidence032 : EnumerationEvidence targets edges prune (state 32).1 (state 32).2 back := enumerationEvidence_of_checked checked032
#print axioms checked032
def input033 : List Char := encodedInput [(64,566545776721104646617115329172695640556065172926043775242887967949534990891326103135088958587666061749404035653484502075627715215240131),(64,280397149734945411682376760417969562037850089711407625321267906280541522665431644787543132556250057292657702069318720787695404059603684),(14,164678160511143989534983526834)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked033 : checkEnumeration targets edges prune (state 33).1 (state 33).2 back input033=some [] := by decide
theorem evidence033 : EnumerationEvidence targets edges prune (state 33).1 (state 33).2 back := enumerationEvidence_of_checked checked033
#print axioms checked033
def input034 : List Char := encodedInput [(36,3760584394057471583213150851054895621466569592962635154604610307946974028739)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked034 : checkEnumeration targets edges prune (state 34).1 (state 34).2 back input034=some [] := by decide
theorem evidence034 : EnumerationEvidence targets edges prune (state 34).1 (state 34).2 back := enumerationEvidence_of_checked checked034
#print axioms checked034
def input035 : List Char := encodedInput [(18,44205457109876044594458024377118892995)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked035 : checkEnumeration targets edges prune (state 35).1 (state 35).2 back input035=some [] := by decide
theorem evidence035 : EnumerationEvidence targets edges prune (state 35).1 (state 35).2 back := enumerationEvidence_of_checked checked035
#print axioms checked035
def input036 : List Char := encodedInput [(18,44205457109871511122634469517713744835)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked036 : checkEnumeration targets edges prune (state 36).1 (state 36).2 back input036=some [] := by decide
theorem evidence036 : EnumerationEvidence targets edges prune (state 36).1 (state 36).2 back := enumerationEvidence_of_checked checked036
#print axioms checked036
def input037 : List Char := encodedInput [(36,3760584394042662042197259996675500898823553438417248933046720735306568180675)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked037 : checkEnumeration targets edges prune (state 37).1 (state 37).2 back input037=some [] := by decide
theorem evidence037 : EnumerationEvidence targets edges prune (state 37).1 (state 37).2 back := enumerationEvidence_of_checked checked037
#print axioms checked037
def input038 : List Char := encodedInput [(36,3760584394042276377066637839009370827921391559392639070856389310166690702275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked038 : checkEnumeration targets edges prune (state 38).1 (state 38).2 back input038=some [] := by decide
theorem evidence038 : EnumerationEvidence targets edges prune (state 38).1 (state 38).2 back := enumerationEvidence_of_checked checked038
#print axioms checked038
def input039 : List Char := encodedInput [(36,3760584394042276377066637839009370827921391559392639070856389310166690702275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked039 : checkEnumeration targets edges prune (state 39).1 (state 39).2 back input039=some [] := by decide
theorem evidence039 : EnumerationEvidence targets edges prune (state 39).1 (state 39).2 back := enumerationEvidence_of_checked checked039
#print axioms checked039
end C3Part09G04
