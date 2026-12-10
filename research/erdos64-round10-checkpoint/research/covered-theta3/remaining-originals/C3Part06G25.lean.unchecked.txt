import C3Split06
namespace C3Part06G25
open CoveredContact C3Split06
open C3Meta06 (edges)
def input123 : List Char := encodedInput [(18,44205457172253416415693566422110970819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked123 : checkEnumeration targets edges prune (state 123).1 (state 123).2 back input123=some [] := by decide
theorem evidence123 : EnumerationEvidence targets edges prune (state 123).1 (state 123).2 back := enumerationEvidence_of_checked checked123
#print axioms checked123
def input124 : List Char := encodedInput [(54,319915139653940687063665482585407135552904719144562272057280347074063628464845878557962055229504623074765953573827)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked124 : checkEnumeration targets edges prune (state 124).1 (state 124).2 back input124=some [] := by decide
theorem evidence124 : EnumerationEvidence targets edges prune (state 124).1 (state 124).2 back := enumerationEvidence_of_checked checked124
#print axioms checked124
def input125 : List Char := encodedInput [(18,44205457109876196845749610869471060931)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked125 : checkEnumeration targets edges prune (state 125).1 (state 125).2 back input125=some [] := by decide
theorem evidence125 : EnumerationEvidence targets edges prune (state 125).1 (state 125).2 back := enumerationEvidence_of_checked checked125
#print axioms checked125
def input126 : List Char := encodedInput [(18,44205457109871512258198604181419074499)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked126 : checkEnumeration targets edges prune (state 126).1 (state 126).2 back input126=some [] := by decide
theorem evidence126 : EnumerationEvidence targets edges prune (state 126).1 (state 126).2 back := enumerationEvidence_of_checked checked126
#print axioms checked126
def input127 : List Char := encodedInput [(54,319907257241040639919837637108393551378872943091768086233722067608528211340595176645925496449396919835781111751619)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked127 : checkEnumeration targets edges prune (state 127).1 (state 127).2 back input127=some [] := by decide
theorem evidence127 : EnumerationEvidence targets edges prune (state 127).1 (state 127).2 back := enumerationEvidence_of_checked checked127
#print axioms checked127
def input128 : List Char := encodedInput [(54,319915139652696141401263948800439181785674792587661509110086218343357970267155599146872204764819440670332634801091)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked128 : checkEnumeration targets edges prune (state 128).1 (state 128).2 back input128=some [] := by decide
theorem evidence128 : EnumerationEvidence targets edges prune (state 128).1 (state 128).2 back := enumerationEvidence_of_checked checked128
#print axioms checked128
def input129 : List Char := encodedInput [(54,319915139652662239015029812115611408001154469456498136463272397321005036416157344267059184247079467076777570739139)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked129 : checkEnumeration targets edges prune (state 129).1 (state 129).2 back input129=some [] := by decide
theorem evidence129 : EnumerationEvidence targets edges prune (state 129).1 (state 129).2 back := enumerationEvidence_of_checked checked129
#print axioms checked129
def input130 : List Char := encodedInput [(18,49563416857990882771689397206905529283)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked130 : checkEnumeration targets edges prune (state 130).1 (state 130).2 back input130=some [] := by decide
theorem evidence130 : EnumerationEvidence targets edges prune (state 130).1 (state 130).2 back := enumerationEvidence_of_checked checked130
#print axioms checked130
end C3Part06G25
