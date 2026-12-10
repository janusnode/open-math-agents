import C3Split02Data
namespace C3Part02G08
open CoveredContact C3Split02
open C3Meta02 (edges)
def input064 : List Char := encodedInput [(18,44204353363000329080011779156170515395)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked064_box : PLift (checkEnumeration targets edges prune (state 64).1 (state 64).2 back input064=some []) := ⟨by decide +kernel⟩
theorem checked064 : checkEnumeration targets edges prune (state 64).1 (state 64).2 back input064=some [] := checked064_box.down
theorem evidence064 : EnumerationEvidence targets edges prune (state 64).1 (state 64).2 back := enumerationEvidence_of_checked checked064
#print axioms checked064
def input065 : List Char := encodedInput [(18,49563416857157479534792562219592459203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked065_box : PLift (checkEnumeration targets edges prune (state 65).1 (state 65).2 back input065=some []) := ⟨by decide +kernel⟩
theorem checked065 : checkEnumeration targets edges prune (state 65).1 (state 65).2 back input065=some [] := checked065_box.down
theorem evidence065 : EnumerationEvidence targets edges prune (state 65).1 (state 65).2 back := enumerationEvidence_of_checked checked065
#print axioms checked065
def input066 : List Char := encodedInput [(18,50243607745620727667667772986870309827)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked066_box : PLift (checkEnumeration targets edges prune (state 66).1 (state 66).2 back input066=some []) := ⟨by decide +kernel⟩
theorem checked066 : checkEnumeration targets edges prune (state 66).1 (state 66).2 back input066=some [] := checked066_box.down
theorem evidence066 : EnumerationEvidence targets edges prune (state 66).1 (state 66).2 back := enumerationEvidence_of_checked checked066
#print axioms checked066
def input067 : List Char := encodedInput [(18,49563416857776449554435252357042021315)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked067_box : PLift (checkEnumeration targets edges prune (state 67).1 (state 67).2 back input067=some []) := ⟨by decide +kernel⟩
theorem checked067 : checkEnumeration targets edges prune (state 67).1 (state 67).2 back input067=some [] := checked067_box.down
theorem evidence067 : EnumerationEvidence targets edges prune (state 67).1 (state 67).2 back := enumerationEvidence_of_checked checked067
#print axioms checked067
def input068 : List Char := encodedInput [(52,21892745103871228582518361194915657871192807949569156470635924340296451664764816245798709525714442458225191875)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked068_box : PLift (checkEnumeration targets edges prune (state 68).1 (state 68).2 back input068=some []) := ⟨by decide +kernel⟩
theorem checked068 : checkEnumeration targets edges prune (state 68).1 (state 68).2 back input068=some [] := checked068_box.down
theorem evidence068 : EnumerationEvidence targets edges prune (state 68).1 (state 68).2 back := enumerationEvidence_of_checked checked068
#print axioms checked068
def input069 : List Char := encodedInput [(18,44204353363000329080011779156170515395)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked069_box : PLift (checkEnumeration targets edges prune (state 69).1 (state 69).2 back input069=some []) := ⟨by decide +kernel⟩
theorem checked069 : checkEnumeration targets edges prune (state 69).1 (state 69).2 back input069=some [] := checked069_box.down
theorem evidence069 : EnumerationEvidence targets edges prune (state 69).1 (state 69).2 back := enumerationEvidence_of_checked checked069
#print axioms checked069
def input070 : List Char := encodedInput [(18,49563416857152667648004619937814160323)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked070_box : PLift (checkEnumeration targets edges prune (state 70).1 (state 70).2 back input070=some []) := ⟨by decide +kernel⟩
theorem checked070 : checkEnumeration targets edges prune (state 70).1 (state 70).2 back input070=some [] := checked070_box.down
theorem evidence070 : EnumerationEvidence targets edges prune (state 70).1 (state 70).2 back := enumerationEvidence_of_checked checked070
#print axioms checked070
def input071 : List Char := encodedInput [(18,49563416857152665082163276616297096131)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked071_box : PLift (checkEnumeration targets edges prune (state 71).1 (state 71).2 back input071=some []) := ⟨by decide +kernel⟩
theorem checked071 : checkEnumeration targets edges prune (state 71).1 (state 71).2 back input071=some [] := checked071_box.down
theorem evidence071 : EnumerationEvidence targets edges prune (state 71).1 (state 71).2 back := enumerationEvidence_of_checked checked071
#print axioms checked071
end C3Part02G08
