import C3Split06
namespace C3Part06G29
open CoveredContact C3Split06
open C3Meta06 (edges)
def input148 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked148 : checkEnumeration targets edges prune (state 148).1 (state 148).2 back input148=some [] := by decide
theorem evidence148 : EnumerationEvidence targets edges prune (state 148).1 (state 148).2 back := enumerationEvidence_of_checked checked148
#print axioms checked148
def input149 : List Char := encodedInput [(18,44205457109871512258198604181419074499)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked149 : checkEnumeration targets edges prune (state 149).1 (state 149).2 back input149=some [] := by decide
theorem evidence149 : EnumerationEvidence targets edges prune (state 149).1 (state 149).2 back := enumerationEvidence_of_checked checked149
#print axioms checked149
def input150 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked150 : checkEnumeration targets edges prune (state 150).1 (state 150).2 back input150=some [] := by decide
theorem evidence150 : EnumerationEvidence targets edges prune (state 150).1 (state 150).2 back := enumerationEvidence_of_checked checked150
#print axioms checked150
end C3Part06G29
