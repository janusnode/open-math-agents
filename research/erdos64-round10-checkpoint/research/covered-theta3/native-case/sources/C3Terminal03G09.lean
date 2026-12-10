import C3Split03Data
namespace C3Terminal03G09
open CoveredContact C3Split03
open C3Meta03 (edges)
def input072 : List Char := encodedInput [(18,44885035455724379013835486995069854659)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked072_box : PLift (checkEnumeration [] edges prune (state 72).1 (state 72).2 back input072=some []) := ⟨by decide +kernel⟩
theorem checked072 : checkEnumeration [] edges prune (state 72).1 (state 72).2 back input072=some [] := checked072_box.down
theorem evidence072 : EnumerationEvidence [] edges prune (state 72).1 (state 72).2 back := enumerationEvidence_of_checked checked072
#print axioms checked072
def input073 : List Char := encodedInput [(18,49563418453803156164916328699473437635)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked073_box : PLift (checkEnumeration [] edges prune (state 73).1 (state 73).2 back input073=some []) := ⟨by decide +kernel⟩
theorem checked073 : checkEnumeration [] edges prune (state 73).1 (state 73).2 back input073=some [] := checked073_box.down
theorem evidence073 : EnumerationEvidence [] edges prune (state 73).1 (state 73).2 back := enumerationEvidence_of_checked checked073
#print axioms checked073
def input074 : List Char := encodedInput [(64,317052636869373586401489312520473489614086299723531937439605786465112116652825612189615577638622921510338626756851397207535887393237955),(64,280397149905482286948540839524566738226034726959740519114335700650987663171452816708879977003662160391345432488369860084920641932961206),(64,412020984328502656723513468255824969645864766201659312687903773262318953283680305172267137528282319227069843897041594782320807453202866),(20,724262298334582556974397634974453966366025)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked074_box : PLift (checkEnumeration [] edges prune (state 74).1 (state 74).2 back input074=some []) := ⟨by decide +kernel⟩
theorem checked074 : checkEnumeration [] edges prune (state 74).1 (state 74).2 back input074=some [] := checked074_box.down
theorem evidence074 : EnumerationEvidence [] edges prune (state 74).1 (state 74).2 back := enumerationEvidence_of_checked checked074
#print axioms checked074
def input075 : List Char := encodedInput [(52,21892745103871254653078893135060459381318338007342413375661392230163493153611551402969814661888916888388119491)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked075_box : PLift (checkEnumeration [] edges prune (state 75).1 (state 75).2 back input075=some []) := ⟨by decide +kernel⟩
theorem checked075 : checkEnumeration [] edges prune (state 75).1 (state 75).2 back input075=some [] := checked075_box.down
theorem evidence075 : EnumerationEvidence [] edges prune (state 75).1 (state 75).2 back := enumerationEvidence_of_checked checked075
#print axioms checked075
def input076 : List Char := encodedInput [(34,229527856083809019176826149719685580220921322215078823392977918016367555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked076_box : PLift (checkEnumeration [] edges prune (state 76).1 (state 76).2 back input076=some []) := ⟨by decide +kernel⟩
theorem checked076 : checkEnumeration [] edges prune (state 76).1 (state 76).2 back input076=some [] := checked076_box.down
theorem evidence076 : EnumerationEvidence [] edges prune (state 76).1 (state 76).2 back := enumerationEvidence_of_checked checked076
#print axioms checked076
def input077 : List Char := encodedInput [(34,229527856081681713076692901686954891245429109227403775817822949960592323)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked077_box : PLift (checkEnumeration [] edges prune (state 77).1 (state 77).2 back input077=some []) := ⟨by decide +kernel⟩
theorem checked077 : checkEnumeration [] edges prune (state 77).1 (state 77).2 back input077=some [] := checked077_box.down
theorem evidence077 : EnumerationEvidence [] edges prune (state 77).1 (state 77).2 back := enumerationEvidence_of_checked checked077
#print axioms checked077
end C3Terminal03G09
