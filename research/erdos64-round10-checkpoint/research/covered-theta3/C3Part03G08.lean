import C3Split03
namespace C3Part03G08
open CoveredContact C3Split03
open C3Meta03 (edges)
def input064 : List Char := encodedInput [(18,44204353365495704268015446318822204355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked064 : checkEnumeration targets edges prune (state 64).1 (state 64).2 back input064=some [] := by decide
theorem evidence064 : EnumerationEvidence targets edges prune (state 64).1 (state 64).2 back := enumerationEvidence_of_checked checked064
#print axioms checked064
def input065 : List Char := encodedInput [(18,49563416857157630650520014048239297475)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked065 : checkEnumeration targets edges prune (state 65).1 (state 65).2 back input065=some [] := by decide
theorem evidence065 : EnumerationEvidence targets edges prune (state 65).1 (state 65).2 back := enumerationEvidence_of_checked checked065
#print axioms checked065
def input066 : List Char := encodedInput [(18,50243607745620728857482765741136389059)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked066 : checkEnumeration targets edges prune (state 66).1 (state 66).2 back input066=some [] := by decide
theorem evidence066 : EnumerationEvidence targets edges prune (state 66).1 (state 66).2 back := enumerationEvidence_of_checked checked066
#print axioms checked066
def input067 : List Char := encodedInput [(18,49563416857795943483276538252484158403)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked067 : checkEnumeration targets edges prune (state 67).1 (state 67).2 back input067=some [] := by decide
theorem evidence067 : EnumerationEvidence targets edges prune (state 67).1 (state 67).2 back := enumerationEvidence_of_checked checked067
#print axioms checked067
def input068 : List Char := encodedInput [(34,257347973645645692517202737484402897953256293522453816655191530552437699)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked068 : checkEnumeration targets edges prune (state 68).1 (state 68).2 back input068=some [] := by decide
theorem evidence068 : EnumerationEvidence targets edges prune (state 68).1 (state 68).2 back := enumerationEvidence_of_checked checked068
#print axioms checked068
def input069 : List Char := encodedInput [(18,44204353365495704268015446318822204355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked069 : checkEnumeration targets edges prune (state 69).1 (state 69).2 back input069=some [] := by decide
theorem evidence069 : EnumerationEvidence targets edges prune (state 69).1 (state 69).2 back := enumerationEvidence_of_checked checked069
#print axioms checked069
def input070 : List Char := encodedInput [(18,49563416857152668837892233236071588803)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked070 : checkEnumeration targets edges prune (state 70).1 (state 70).2 back input070=some [] := by decide
theorem evidence070 : EnumerationEvidence targets edges prune (state 70).1 (state 70).2 back := enumerationEvidence_of_checked checked070
#print axioms checked070
def input071 : List Char := encodedInput [(18,49563416857152666262754897333708399555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked071 : checkEnumeration targets edges prune (state 71).1 (state 71).2 back input071=some [] := by decide
theorem evidence071 : EnumerationEvidence targets edges prune (state 71).1 (state 71).2 back := enumerationEvidence_of_checked checked071
#print axioms checked071
end C3Part03G08
