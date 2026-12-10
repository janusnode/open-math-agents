import C3Split06Data
namespace C3Terminal06G29
open CoveredContact C3Split06
open C3Meta06 (edges)
def input148 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked148_box : PLift (checkEnumeration [] edges prune (state 148).1 (state 148).2 back input148=some []) := ⟨by decide +kernel⟩
theorem checked148 : checkEnumeration [] edges prune (state 148).1 (state 148).2 back input148=some [] := checked148_box.down
theorem evidence148 : EnumerationEvidence [] edges prune (state 148).1 (state 148).2 back := enumerationEvidence_of_checked checked148
#print axioms checked148
def input149 : List Char := encodedInput [(18,44205457109871512258198604181419074499)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked149_box : PLift (checkEnumeration [] edges prune (state 149).1 (state 149).2 back input149=some []) := ⟨by decide +kernel⟩
theorem checked149 : checkEnumeration [] edges prune (state 149).1 (state 149).2 back input149=some [] := checked149_box.down
theorem evidence149 : EnumerationEvidence [] edges prune (state 149).1 (state 149).2 back := enumerationEvidence_of_checked checked149
#print axioms checked149
def input150 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked150_box : PLift (checkEnumeration [] edges prune (state 150).1 (state 150).2 back input150=some []) := ⟨by decide +kernel⟩
theorem checked150 : checkEnumeration [] edges prune (state 150).1 (state 150).2 back input150=some [] := checked150_box.down
theorem evidence150 : EnumerationEvidence [] edges prune (state 150).1 (state 150).2 back := enumerationEvidence_of_checked checked150
#print axioms checked150
end C3Terminal06G29
