import C3Split06Data
namespace C3Terminal06G25
open CoveredContact C3Split06
open C3Meta06 (edges)
def input123 : List Char := encodedInput [(18,44205457172253416415693566422110970819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked123_box : PLift (checkEnumeration [] edges prune (state 123).1 (state 123).2 back input123=some []) := ⟨by decide +kernel⟩
theorem checked123 : checkEnumeration [] edges prune (state 123).1 (state 123).2 back input123=some [] := checked123_box.down
theorem evidence123 : EnumerationEvidence [] edges prune (state 123).1 (state 123).2 back := enumerationEvidence_of_checked checked123
#print axioms checked123
def input124 : List Char := encodedInput [(54,319915139653940687063665482585407135552904719144562272057280347074063628464845878557962055229504623074765953573827)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked124_box : PLift (checkEnumeration [] edges prune (state 124).1 (state 124).2 back input124=some []) := ⟨by decide +kernel⟩
theorem checked124 : checkEnumeration [] edges prune (state 124).1 (state 124).2 back input124=some [] := checked124_box.down
theorem evidence124 : EnumerationEvidence [] edges prune (state 124).1 (state 124).2 back := enumerationEvidence_of_checked checked124
#print axioms checked124
def input125 : List Char := encodedInput [(18,44205457109876196845749610869471060931)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked125_box : PLift (checkEnumeration [] edges prune (state 125).1 (state 125).2 back input125=some []) := ⟨by decide +kernel⟩
theorem checked125 : checkEnumeration [] edges prune (state 125).1 (state 125).2 back input125=some [] := checked125_box.down
theorem evidence125 : EnumerationEvidence [] edges prune (state 125).1 (state 125).2 back := enumerationEvidence_of_checked checked125
#print axioms checked125
def input126 : List Char := encodedInput [(18,44205457109871512258198604181419074499)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked126_box : PLift (checkEnumeration [] edges prune (state 126).1 (state 126).2 back input126=some []) := ⟨by decide +kernel⟩
theorem checked126 : checkEnumeration [] edges prune (state 126).1 (state 126).2 back input126=some [] := checked126_box.down
theorem evidence126 : EnumerationEvidence [] edges prune (state 126).1 (state 126).2 back := enumerationEvidence_of_checked checked126
#print axioms checked126
def input127 : List Char := encodedInput [(54,319907257241040639919837637108393551378872943091768086233722067608528211340595176645925496449396919835781111751619)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked127_box : PLift (checkEnumeration [] edges prune (state 127).1 (state 127).2 back input127=some []) := ⟨by decide +kernel⟩
theorem checked127 : checkEnumeration [] edges prune (state 127).1 (state 127).2 back input127=some [] := checked127_box.down
theorem evidence127 : EnumerationEvidence [] edges prune (state 127).1 (state 127).2 back := enumerationEvidence_of_checked checked127
#print axioms checked127
def input128 : List Char := encodedInput [(54,319915139652696141401263948800439181785674792587661509110086218343357970267155599146872204764819440670332634801091)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked128_box : PLift (checkEnumeration [] edges prune (state 128).1 (state 128).2 back input128=some []) := ⟨by decide +kernel⟩
theorem checked128 : checkEnumeration [] edges prune (state 128).1 (state 128).2 back input128=some [] := checked128_box.down
theorem evidence128 : EnumerationEvidence [] edges prune (state 128).1 (state 128).2 back := enumerationEvidence_of_checked checked128
#print axioms checked128
def input129 : List Char := encodedInput [(54,319915139652662239015029812115611408001154469456498136463272397321005036416157344267059184247079467076777570739139)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked129_box : PLift (checkEnumeration [] edges prune (state 129).1 (state 129).2 back input129=some []) := ⟨by decide +kernel⟩
theorem checked129 : checkEnumeration [] edges prune (state 129).1 (state 129).2 back input129=some [] := checked129_box.down
theorem evidence129 : EnumerationEvidence [] edges prune (state 129).1 (state 129).2 back := enumerationEvidence_of_checked checked129
#print axioms checked129
def input130 : List Char := encodedInput [(18,49563416857990882771689397206905529283)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked130_box : PLift (checkEnumeration [] edges prune (state 130).1 (state 130).2 back input130=some []) := ⟨by decide +kernel⟩
theorem checked130 : checkEnumeration [] edges prune (state 130).1 (state 130).2 back input130=some [] := checked130_box.down
theorem evidence130 : EnumerationEvidence [] edges prune (state 130).1 (state 130).2 back := enumerationEvidence_of_checked checked130
#print axioms checked130
end C3Terminal06G25
