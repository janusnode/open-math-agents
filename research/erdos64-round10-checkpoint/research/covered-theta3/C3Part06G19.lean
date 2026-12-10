import C3Split06
namespace C3Part06G19
open CoveredContact C3Split06
open C3Meta06 (edges)
def input100 : List Char := encodedInput [(54,319915139653940569928120179797891792940166015955524715723676305831522829667697797428764491886809051030196553786307)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked100 : checkEnumeration targets edges prune (state 100).1 (state 100).2 back input100=some [] := by decide
theorem evidence100 : EnumerationEvidence targets edges prune (state 100).1 (state 100).2 back := enumerationEvidence_of_checked checked100
#print axioms checked100
def input101 : List Char := encodedInput [(18,49563416857159444039249435992001356739)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked101 : checkEnumeration targets edges prune (state 101).1 (state 101).2 back input101=some [] := by decide
theorem evidence101 : EnumerationEvidence targets edges prune (state 101).1 (state 101).2 back := enumerationEvidence_of_checked checked101
#print axioms checked101
end C3Part06G19
