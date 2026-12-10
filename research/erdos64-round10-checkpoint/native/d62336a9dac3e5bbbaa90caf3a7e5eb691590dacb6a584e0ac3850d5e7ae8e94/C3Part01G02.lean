import C3Split01Data
namespace C3Part01G02
open CoveredContact C3Split01
open C3Meta01 (edges)
def input009 : List Char := encodedInput [(54,358690724226900232335632291412602431916524773447213567456306611352814922219327422640127616719309572129842698970051)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked009_box : PLift (checkEnumeration targets edges prune (state 9).1 (state 9).2 back input009=some []) := ⟨by decide +kernel⟩
theorem checked009 : checkEnumeration targets edges prune (state 9).1 (state 9).2 back input009=some [] := checked009_box.down
theorem evidence009 : EnumerationEvidence targets edges prune (state 9).1 (state 9).2 back := enumerationEvidence_of_checked checked009
#print axioms checked009
def input010 : List Char := encodedInput [(36,3760491954116288602688621166832101164821086597465248496447126330424706261955)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked010_box : PLift (checkEnumeration targets edges prune (state 10).1 (state 10).2 back input010=some []) := ⟨by decide +kernel⟩
theorem checked010 : checkEnumeration targets edges prune (state 10).1 (state 10).2 back input010=some [] := checked010_box.down
theorem evidence010 : EnumerationEvidence targets edges prune (state 10).1 (state 10).2 back := enumerationEvidence_of_checked checked010
#print axioms checked010
def input011 : List Char := encodedInput [(18,49563416857152625155856102941816267715)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked011_box : PLift (checkEnumeration targets edges prune (state 11).1 (state 11).2 back input011=some []) := ⟨by decide +kernel⟩
theorem checked011 : checkEnumeration targets edges prune (state 11).1 (state 11).2 back input011=some [] := checked011_box.down
theorem evidence011 : EnumerationEvidence targets edges prune (state 11).1 (state 11).2 back := enumerationEvidence_of_checked checked011
#print axioms checked011
def input012 : List Char := encodedInput [(18,49563416857152625155856102941816267715)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked012_box : PLift (checkEnumeration targets edges prune (state 12).1 (state 12).2 back input012=some []) := ⟨by decide +kernel⟩
theorem checked012 : checkEnumeration targets edges prune (state 12).1 (state 12).2 back input012=some [] := checked012_box.down
theorem evidence012 : EnumerationEvidence targets edges prune (state 12).1 (state 12).2 back := enumerationEvidence_of_checked checked012
#print axioms checked012
def input013 : List Char := encodedInput [(54,319915183608659665832890417656836978570240214665549741578989328298228731785323143749116458957811916003688577819587)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked013_box : PLift (checkEnumeration targets edges prune (state 13).1 (state 13).2 back input013=some []) := ⟨by decide +kernel⟩
theorem checked013 : checkEnumeration targets edges prune (state 13).1 (state 13).2 back input013=some [] := checked013_box.down
theorem evidence013 : EnumerationEvidence targets edges prune (state 13).1 (state 13).2 back := enumerationEvidence_of_checked checked013
#print axioms checked013
def input014 : List Char := encodedInput [(36,4216389200210736717793913523549214709996125595852755580636109644916117529539)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked014_box : PLift (checkEnumeration targets edges prune (state 14).1 (state 14).2 back input014=some []) := ⟨by decide +kernel⟩
theorem checked014 : checkEnumeration targets edges prune (state 14).1 (state 14).2 back input014=some [] := checked014_box.down
theorem evidence014 : EnumerationEvidence targets edges prune (state 14).1 (state 14).2 back := enumerationEvidence_of_checked checked014
#print axioms checked014
def input015 : List Char := encodedInput [(64,400574704885951347452028812631069638080725969173229682692820102010078119479993200007184677659960835022014701340705909174336962037556163),(44,270978700843443645601252917847960845841098293978472909524291538075011196504945498086448720967)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked015_box : PLift (checkEnumeration targets edges prune (state 15).1 (state 15).2 back input015=some []) := ⟨by decide +kernel⟩
theorem checked015 : checkEnumeration targets edges prune (state 15).1 (state 15).2 back input015=some [] := checked015_box.down
theorem evidence015 : EnumerationEvidence targets edges prune (state 15).1 (state 15).2 back := enumerationEvidence_of_checked checked015
#print axioms checked015
def input016 : List Char := encodedInput [(64,400574704885951347452028812631069638080725969173229682692820102010078119479993200007184677659960835022014701340705909174336962037556163),(26,3185339320322426750387318210425977549937799622504639559)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked016_box : PLift (checkEnumeration targets edges prune (state 16).1 (state 16).2 back input016=some []) := ⟨by decide +kernel⟩
theorem checked016 : checkEnumeration targets edges prune (state 16).1 (state 16).2 back input016=some [] := checked016_box.down
theorem evidence016 : EnumerationEvidence targets edges prune (state 16).1 (state 16).2 back := enumerationEvidence_of_checked checked016
#print axioms checked016
end C3Part01G02
