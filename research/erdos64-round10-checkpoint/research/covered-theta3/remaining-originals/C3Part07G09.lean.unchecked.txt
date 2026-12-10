import C3Split07
namespace C3Part07G09
open CoveredContact C3Split07
open C3Meta07 (edges)
def input072 : List Char := encodedInput [(18,44205457109875892631269719288400585667)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked072 : checkEnumeration targets edges prune (state 72).1 (state 72).2 back input072=some [] := by decide
theorem evidence072 : EnumerationEvidence targets edges prune (state 72).1 (state 72).2 back := enumerationEvidence_of_checked checked072
#print axioms checked072
def input073 : List Char := encodedInput [(18,44205457109871510275173616257642275779)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked073 : checkEnumeration targets edges prune (state 73).1 (state 73).2 back input073=some [] := by decide
theorem evidence073 : EnumerationEvidence targets edges prune (state 73).1 (state 73).2 back := enumerationEvidence_of_checked checked073
#print axioms checked073
def input074 : List Char := encodedInput [(54,319907150915878239254073191105610351357688578186616019498656239302491492196940717165251116198757167520154401924035)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked074 : checkEnumeration targets edges prune (state 74).1 (state 74).2 back input074=some [] := by decide
theorem evidence074 : EnumerationEvidence targets edges prune (state 74).1 (state 74).2 back := enumerationEvidence_of_checked checked074
#print axioms checked074
def input075 : List Char := encodedInput [(36,4388239478350147236127537023130792231623527841484675100725527544299493548995)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked075 : checkEnumeration targets edges prune (state 75).1 (state 75).2 back input075=some [] := by decide
theorem evidence075 : EnumerationEvidence targets edges prune (state 75).1 (state 75).2 back := enumerationEvidence_of_checked checked075
#print axioms checked075
def input076 : List Char := encodedInput [(36,3760584394042649114598909669709489346586298541176017707256235666614275285955)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked076 : checkEnumeration targets edges prune (state 76).1 (state 76).2 back input076=some [] := by decide
theorem evidence076 : EnumerationEvidence targets edges prune (state 76).1 (state 76).2 back := enumerationEvidence_of_checked checked076
#print axioms checked076
def input077 : List Char := encodedInput [(36,3760584394042276304972641583965563611380875391452228173805581955645727056835)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked077 : checkEnumeration targets edges prune (state 77).1 (state 77).2 back input077=some [] := by decide
theorem evidence077 : EnumerationEvidence targets edges prune (state 77).1 (state 77).2 back := enumerationEvidence_of_checked checked077
#print axioms checked077
def input078 : List Char := encodedInput [(18,44205464456253921944643435794967307203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked078 : checkEnumeration targets edges prune (state 78).1 (state 78).2 back input078=some [] := by decide
theorem evidence078 : EnumerationEvidence targets edges prune (state 78).1 (state 78).2 back := enumerationEvidence_of_checked checked078
#print axioms checked078
def input079 : List Char := encodedInput [(36,4216389200210814147363569397495838470898793358099328727480703920522174145475)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked079 : checkEnumeration targets edges prune (state 79).1 (state 79).2 back input079=some [] := by decide
theorem evidence079 : EnumerationEvidence targets edges prune (state 79).1 (state 79).2 back := enumerationEvidence_of_checked checked079
#print axioms checked079
end C3Part07G09
