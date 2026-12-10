import C3Split06
namespace C3Part06G26
open CoveredContact C3Split06
open C3Meta06 (edges)
def input131 : List Char := encodedInput [(36,3760585073347808652372624925924539005660368386961525179977285387235621610435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked131 : checkEnumeration targets edges prune (state 131).1 (state 131).2 back input131=some [] := by decide
theorem evidence131 : EnumerationEvidence targets edges prune (state 131).1 (state 131).2 back := enumerationEvidence_of_checked checked131
#print axioms checked131
def input132 : List Char := encodedInput [(18,44205465095069667842127325776506004419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked132 : checkEnumeration targets edges prune (state 132).1 (state 132).2 back input132=some [] := by decide
theorem evidence132 : EnumerationEvidence targets edges prune (state 132).1 (state 132).2 back := enumerationEvidence_of_checked checked132
#print axioms checked132
def input133 : List Char := encodedInput [(18,44205457109875890235870942634584056771)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked133 : checkEnumeration targets edges prune (state 133).1 (state 133).2 back input133=some [] := by decide
theorem evidence133 : EnumerationEvidence targets edges prune (state 133).1 (state 133).2 back := enumerationEvidence_of_checked checked133
#print axioms checked133
def input134 : List Char := encodedInput [(64,400574704885951347452028812587384509766586801051792248587978601428480451834932574772103745429277987050308469717837944540068115976561603),(8,37443478620498032)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked134 : checkEnumeration targets edges prune (state 134).1 (state 134).2 back input134=some [] := by decide
theorem evidence134 : EnumerationEvidence targets edges prune (state 134).1 (state 134).2 back := enumerationEvidence_of_checked checked134
#print axioms checked134
def input135 : List Char := encodedInput [(36,4216389200245190582931704939634140491716722019327057243380685865528584856515)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked135 : checkEnumeration targets edges prune (state 135).1 (state 135).2 back input135=some [] := by decide
theorem evidence135 : EnumerationEvidence targets edges prune (state 135).1 (state 135).2 back := enumerationEvidence_of_checked checked135
#print axioms checked135
def input136 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked136 : checkEnumeration targets edges prune (state 136).1 (state 136).2 back input136=some [] := by decide
theorem evidence136 : EnumerationEvidence targets edges prune (state 136).1 (state 136).2 back := enumerationEvidence_of_checked checked136
#print axioms checked136
def input137 : List Char := encodedInput [(36,3760584394057303175134401010965767696650307300089223976691153916272212468675)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked137 : checkEnumeration targets edges prune (state 137).1 (state 137).2 back input137=some [] := by decide
theorem evidence137 : EnumerationEvidence targets edges prune (state 137).1 (state 137).2 back := enumerationEvidence_of_checked checked137
#print axioms checked137
def input138 : List Char := encodedInput [(54,319915139653940569937506841576841104825691013687715130289911811868477807908430933605344303177340352825779550954435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked138 : checkEnumeration targets edges prune (state 138).1 (state 138).2 back input138=some [] := by decide
theorem evidence138 : EnumerationEvidence targets edges prune (state 138).1 (state 138).2 back := enumerationEvidence_of_checked checked138
#print axioms checked138
end C3Part06G26
