import C3Split06
namespace C3Part06G04
open CoveredContact C3Split06
open C3Meta06 (edges)
def input025 : List Char := encodedInput [(36,3760491736738956016740939083541758040514252448882740578793080923730597389251)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked025 : checkEnumeration targets edges prune (state 25).1 (state 25).2 back input025=some [] := by decide
theorem evidence025 : EnumerationEvidence targets edges prune (state 25).1 (state 25).2 back := enumerationEvidence_of_checked checked025
#print axioms checked025
end C3Part06G04
