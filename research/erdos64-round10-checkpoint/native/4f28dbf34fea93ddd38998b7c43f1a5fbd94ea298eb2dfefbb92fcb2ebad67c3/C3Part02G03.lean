import C3Split02Data
namespace C3Part02G03
open CoveredContact C3Split02
open C3Meta02 (edges)
def input024 : List Char := encodedInput [(18,50243607745620727667667772986870309827)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked024_box : PLift (checkEnumeration targets edges prune (state 24).1 (state 24).2 back input024=some []) := ⟨by decide +kernel⟩
theorem checked024 : checkEnumeration targets edges prune (state 24).1 (state 24).2 back input024=some [] := checked024_box.down
theorem evidence024 : EnumerationEvidence targets edges prune (state 24).1 (state 24).2 back := enumerationEvidence_of_checked checked024
#print axioms checked024
def input025 : List Char := encodedInput [(18,50243607745620727667667772986870309827)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked025_box : PLift (checkEnumeration targets edges prune (state 25).1 (state 25).2 back input025=some []) := ⟨by decide +kernel⟩
theorem checked025 : checkEnumeration targets edges prune (state 25).1 (state 25).2 back input025=some [] := checked025_box.down
theorem evidence025 : EnumerationEvidence targets edges prune (state 25).1 (state 25).2 back := enumerationEvidence_of_checked checked025
#print axioms checked025
def input026 : List Char := encodedInput [(54,358690724226857410133752348575142381200516960025274874620425766390966587636175524468438433611178564350185132794819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked026_box : PLift (checkEnumeration targets edges prune (state 26).1 (state 26).2 back input026=some []) := ⟨by decide +kernel⟩
theorem checked026 : checkEnumeration targets edges prune (state 26).1 (state 26).2 back input026=some [] := checked026_box.down
theorem evidence026 : EnumerationEvidence targets edges prune (state 26).1 (state 26).2 back := enumerationEvidence_of_checked checked026
#print axioms checked026
def input027 : List Char := encodedInput [(18,44204369525545444211004785281974674371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked027_box : PLift (checkEnumeration targets edges prune (state 27).1 (state 27).2 back input027=some []) := ⟨by decide +kernel⟩
theorem checked027 : checkEnumeration targets edges prune (state 27).1 (state 27).2 back input027=some [] := checked027_box.down
theorem evidence027 : EnumerationEvidence targets edges prune (state 27).1 (state 27).2 back := enumerationEvidence_of_checked checked027
#print axioms checked027
def input028 : List Char := encodedInput [(18,49563416857776449554435252357042021315)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked028_box : PLift (checkEnumeration targets edges prune (state 28).1 (state 28).2 back input028=some []) := ⟨by decide +kernel⟩
theorem checked028 : checkEnumeration targets edges prune (state 28).1 (state 28).2 back input028=some [] := checked028_box.down
theorem evidence028 : EnumerationEvidence targets edges prune (state 28).1 (state 28).2 back := enumerationEvidence_of_checked checked028
#print axioms checked028
def input029 : List Char := encodedInput [(18,49563416857776449554435252357042021315)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked029_box : PLift (checkEnumeration targets edges prune (state 29).1 (state 29).2 back input029=some []) := ⟨by decide +kernel⟩
theorem checked029 : checkEnumeration targets edges prune (state 29).1 (state 29).2 back input029=some [] := checked029_box.down
theorem evidence029 : EnumerationEvidence targets edges prune (state 29).1 (state 29).2 back := enumerationEvidence_of_checked checked029
#print axioms checked029
def input030 : List Char := encodedInput [(18,44205457154825541800129072239546737603)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked030_box : PLift (checkEnumeration targets edges prune (state 30).1 (state 30).2 back input030=some []) := ⟨by decide +kernel⟩
theorem checked030 : checkEnumeration targets edges prune (state 30).1 (state 30).2 back input030=some [] := checked030_box.down
theorem evidence030 : EnumerationEvidence targets edges prune (state 30).1 (state 30).2 back := enumerationEvidence_of_checked checked030
#print axioms checked030
def input031 : List Char := encodedInput [(18,44205457154825541800129072239546737603)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked031_box : PLift (checkEnumeration targets edges prune (state 31).1 (state 31).2 back input031=some []) := ⟨by decide +kernel⟩
theorem checked031 : checkEnumeration targets edges prune (state 31).1 (state 31).2 back input031=some [] := checked031_box.down
theorem evidence031 : EnumerationEvidence targets edges prune (state 31).1 (state 31).2 back := enumerationEvidence_of_checked checked031
#print axioms checked031
end C3Part02G03
