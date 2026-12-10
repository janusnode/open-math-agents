import C3Split06Data
namespace C3Terminal06G23
open CoveredContact C3Split06
open C3Meta06 (edges)
def input121 : List Char := encodedInput [(36,4216389200210259056239583486717903631424665205298362289743277585308171641795)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked121_box : PLift (checkEnumeration [] edges prune (state 121).1 (state 121).2 back input121=some []) := ⟨by decide +kernel⟩
theorem checked121 : checkEnumeration [] edges prune (state 121).1 (state 121).2 back input121=some [] := checked121_box.down
theorem evidence121 : EnumerationEvidence [] edges prune (state 121).1 (state 121).2 back := enumerationEvidence_of_checked checked121
#print axioms checked121
end C3Terminal06G23
