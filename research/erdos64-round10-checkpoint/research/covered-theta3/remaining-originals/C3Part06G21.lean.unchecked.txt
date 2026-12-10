import C3Split06
namespace C3Part06G21
open CoveredContact C3Split06
open C3Meta06 (edges)
def input105 : List Char := encodedInput [(18,44205457109871512654803601766174434243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked105 : checkEnumeration targets edges prune (state 105).1 (state 105).2 back input105=some [] := by decide
theorem evidence105 : EnumerationEvidence targets edges prune (state 105).1 (state 105).2 back := enumerationEvidence_of_checked checked105
#print axioms checked105
def input106 : List Char := encodedInput [(18,44885049030974849817315581538866095043)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked106 : checkEnumeration targets edges prune (state 106).1 (state 106).2 back input106=some [] := by decide
theorem evidence106 : EnumerationEvidence targets edges prune (state 106).1 (state 106).2 back := enumerationEvidence_of_checked checked106
#print axioms checked106
def input107 : List Char := encodedInput [(36,3760491738012446976857655788718307743698975159917415747325152913385369379779)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked107 : checkEnumeration targets edges prune (state 107).1 (state 107).2 back input107=some [] := by decide
theorem evidence107 : EnumerationEvidence targets edges prune (state 107).1 (state 107).2 back := enumerationEvidence_of_checked checked107
#print axioms checked107
def input108 : List Char := encodedInput [(36,3760584394057303175134401010965767696648287209778057963332209398884846019523)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked108 : checkEnumeration targets edges prune (state 108).1 (state 108).2 back input108=some [] := by decide
theorem evidence108 : EnumerationEvidence targets edges prune (state 108).1 (state 108).2 back := enumerationEvidence_of_checked checked108
#print axioms checked108
def input109 : List Char := encodedInput [(36,4216389200210259056239581162930300275289025261439478270853276331447715374019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked109 : checkEnumeration targets edges prune (state 109).1 (state 109).2 back input109=some [] := by decide
theorem evidence109 : EnumerationEvidence targets edges prune (state 109).1 (state 109).2 back := enumerationEvidence_of_checked checked109
#print axioms checked109
def input110 : List Char := encodedInput [(18,49563416857159444039249435992001356739)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked110 : checkEnumeration targets edges prune (state 110).1 (state 110).2 back input110=some [] := by decide
theorem evidence110 : EnumerationEvidence targets edges prune (state 110).1 (state 110).2 back := enumerationEvidence_of_checked checked110
#print axioms checked110
def input111 : List Char := encodedInput [(36,4216389200210259056238623353217259094752551294547509327613503360497282196419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked111 : checkEnumeration targets edges prune (state 111).1 (state 111).2 back input111=some [] := by decide
theorem evidence111 : EnumerationEvidence targets edges prune (state 111).1 (state 111).2 back := enumerationEvidence_of_checked checked111
#print axioms checked111
def input112 : List Char := encodedInput [(18,49563416857159444039249435992001356739)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked112 : checkEnumeration targets edges prune (state 112).1 (state 112).2 back input112=some [] := by decide
theorem evidence112 : EnumerationEvidence targets edges prune (state 112).1 (state 112).2 back := enumerationEvidence_of_checked checked112
#print axioms checked112
end C3Part06G21
