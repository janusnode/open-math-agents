import C3Split06
namespace C3Part06G23
open CoveredContact C3Split06
open C3Meta06 (edges)
def input121 : List Char := encodedInput [(36,4216389200210259056239583486717903631424665205298362289743277585308171641795)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked121 : checkEnumeration targets edges prune (state 121).1 (state 121).2 back input121=some [] := by decide
theorem evidence121 : EnumerationEvidence targets edges prune (state 121).1 (state 121).2 back := enumerationEvidence_of_checked checked121
#print axioms checked121
end C3Part06G23
