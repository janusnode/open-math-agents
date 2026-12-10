import C3Split07Data
namespace C3Terminal07G17
open CoveredContact C3Split07
open C3Meta07 (edges)
def input136 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked136_box : PLift (checkEnumeration [] edges prune (state 136).1 (state 136).2 back input136=some []) := ⟨by decide +kernel⟩
theorem checked136 : checkEnumeration [] edges prune (state 136).1 (state 136).2 back input136=some [] := checked136_box.down
theorem evidence136 : EnumerationEvidence [] edges prune (state 136).1 (state 136).2 back := enumerationEvidence_of_checked checked136
#print axioms checked136
def input137 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked137_box : PLift (checkEnumeration [] edges prune (state 137).1 (state 137).2 back input137=some []) := ⟨by decide +kernel⟩
theorem checked137 : checkEnumeration [] edges prune (state 137).1 (state 137).2 back input137=some [] := checked137_box.down
theorem evidence137 : EnumerationEvidence [] edges prune (state 137).1 (state 137).2 back := enumerationEvidence_of_checked checked137
#print axioms checked137
def input138 : List Char := encodedInput [(54,319915139653940569802964689411900967799832712859652521306335636473082668681844053531721682393190348054482037515203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked138_box : PLift (checkEnumeration [] edges prune (state 138).1 (state 138).2 back input138=some []) := ⟨by decide +kernel⟩
theorem checked138 : checkEnumeration [] edges prune (state 138).1 (state 138).2 back input138=some [] := checked138_box.down
theorem evidence138 : EnumerationEvidence [] edges prune (state 138).1 (state 138).2 back := enumerationEvidence_of_checked checked138
#print axioms checked138
def input139 : List Char := encodedInput [(64,555191648295509650847514713115420209826810805910669501432893475497502628391541895816938595533211561003016260199486679335071288428080067),(64,280397149734945411682371911592912950982030159263407083241645314633577756137964794245547184951450745713477470003987578870304224518138202),(64,469657620069082712591413453332041179755269643939095885212760440899631299619735330787016386330755483148621497506920286689870826601241010),(58,96285308121604411390188447660983954091685626088585375161406106904990475794784291970081975351110956570503001489597579422291)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked139_box : PLift (checkEnumeration [] edges prune (state 139).1 (state 139).2 back input139=some []) := ⟨by decide +kernel⟩
theorem checked139 : checkEnumeration [] edges prune (state 139).1 (state 139).2 back input139=some [] := checked139_box.down
theorem evidence139 : EnumerationEvidence [] edges prune (state 139).1 (state 139).2 back := enumerationEvidence_of_checked checked139
#print axioms checked139
def input140 : List Char := encodedInput [(18,49563416857951894914006825416021255107)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked140_box : PLift (checkEnumeration [] edges prune (state 140).1 (state 140).2 back input140=some []) := ⟨by decide +kernel⟩
theorem checked140 : checkEnumeration [] edges prune (state 140).1 (state 140).2 back input140=some [] := checked140_box.down
theorem evidence140 : EnumerationEvidence [] edges prune (state 140).1 (state 140).2 back := enumerationEvidence_of_checked checked140
#print axioms checked140
def input141 : List Char := encodedInput [(36,4216389200245190582929484766650864567768047038571531803463862301018339156931)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked141_box : PLift (checkEnumeration [] edges prune (state 141).1 (state 141).2 back input141=some []) := ⟨by decide +kernel⟩
theorem checked141 : checkEnumeration [] edges prune (state 141).1 (state 141).2 back input141=some [] := checked141_box.down
theorem evidence141 : EnumerationEvidence [] edges prune (state 141).1 (state 141).2 back := enumerationEvidence_of_checked checked141
#print axioms checked141
def input142 : List Char := encodedInput [(18,49563416857152625007130372339625894851)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked142_box : PLift (checkEnumeration [] edges prune (state 142).1 (state 142).2 back input142=some []) := ⟨by decide +kernel⟩
theorem checked142 : checkEnumeration [] edges prune (state 142).1 (state 142).2 back input142=some [] := checked142_box.down
theorem evidence142 : EnumerationEvidence [] edges prune (state 142).1 (state 142).2 back := enumerationEvidence_of_checked checked142
#print axioms checked142
def input143 : List Char := encodedInput [(36,3760584399349347661676295210004431201317421206923223624871383027032238334915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked143_box : PLift (checkEnumeration [] edges prune (state 143).1 (state 143).2 back input143=some []) := ⟨by decide +kernel⟩
theorem checked143 : checkEnumeration [] edges prune (state 143).1 (state 143).2 back input143=some [] := checked143_box.down
theorem evidence143 : EnumerationEvidence [] edges prune (state 143).1 (state 143).2 back := enumerationEvidence_of_checked checked143
#print axioms checked143
end C3Terminal07G17
