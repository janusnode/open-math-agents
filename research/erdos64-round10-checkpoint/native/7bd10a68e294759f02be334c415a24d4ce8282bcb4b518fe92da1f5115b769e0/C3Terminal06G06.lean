import C3Split06Data
namespace C3Terminal06G06
open CoveredContact C3Split06
open C3Meta06 (edges)
def input027 : List Char := encodedInput [(18,49563416857152680718030133744032818115)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked027_box : PLift (checkEnumeration [] edges prune (state 27).1 (state 27).2 back input027=some []) := ⟨by decide +kernel⟩
theorem checked027 : checkEnumeration [] edges prune (state 27).1 (state 27).2 back input027=some [] := checked027_box.down
theorem evidence027 : EnumerationEvidence [] edges prune (state 27).1 (state 27).2 back := enumerationEvidence_of_checked checked027
#print axioms checked027
def input028 : List Char := encodedInput [(36,4216389200210263795462447052237027044863277541105818412940442431883974550467)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked028_box : PLift (checkEnumeration [] edges prune (state 28).1 (state 28).2 back input028=some []) := ⟨by decide +kernel⟩
theorem checked028 : checkEnumeration [] edges prune (state 28).1 (state 28).2 back input028=some [] := checked028_box.down
theorem evidence028 : EnumerationEvidence [] edges prune (state 28).1 (state 28).2 back := enumerationEvidence_of_checked checked028
#print axioms checked028
def input029 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked029_box : PLift (checkEnumeration [] edges prune (state 29).1 (state 29).2 back input029=some []) := ⟨by decide +kernel⟩
theorem checked029 : checkEnumeration [] edges prune (state 29).1 (state 29).2 back input029=some [] := checked029_box.down
theorem evidence029 : EnumerationEvidence [] edges prune (state 29).1 (state 29).2 back := enumerationEvidence_of_checked checked029
#print axioms checked029
def input030 : List Char := encodedInput [(18,44205457177246582282156888570941154243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked030_box : PLift (checkEnumeration [] edges prune (state 30).1 (state 30).2 back input030=some []) := ⟨by decide +kernel⟩
theorem checked030 : checkEnumeration [] edges prune (state 30).1 (state 30).2 back input030=some [] := checked030_box.down
theorem evidence030 : EnumerationEvidence [] edges prune (state 30).1 (state 30).2 back := enumerationEvidence_of_checked checked030
#print axioms checked030
def input031 : List Char := encodedInput [(54,319907257241040639923923931276920530467471640342209642232972200824946644785041625452590006442862685337560640398275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked031_box : PLift (checkEnumeration [] edges prune (state 31).1 (state 31).2 back input031=some []) := ⟨by decide +kernel⟩
theorem checked031 : checkEnumeration [] edges prune (state 31).1 (state 31).2 back input031=some [] := checked031_box.down
theorem evidence031 : EnumerationEvidence [] edges prune (state 31).1 (state 31).2 back := enumerationEvidence_of_checked checked031
#print axioms checked031
def input032 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked032_box : PLift (checkEnumeration [] edges prune (state 32).1 (state 32).2 back input032=some []) := ⟨by decide +kernel⟩
theorem checked032 : checkEnumeration [] edges prune (state 32).1 (state 32).2 back input032=some [] := checked032_box.down
theorem evidence032 : EnumerationEvidence [] edges prune (state 32).1 (state 32).2 back := enumerationEvidence_of_checked checked032
#print axioms checked032
def input033 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked033_box : PLift (checkEnumeration [] edges prune (state 33).1 (state 33).2 back input033=some []) := ⟨by decide +kernel⟩
theorem checked033 : checkEnumeration [] edges prune (state 33).1 (state 33).2 back input033=some [] := checked033_box.down
theorem evidence033 : EnumerationEvidence [] edges prune (state 33).1 (state 33).2 back := enumerationEvidence_of_checked checked033
#print axioms checked033
def input034 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked034_box : PLift (checkEnumeration [] edges prune (state 34).1 (state 34).2 back input034=some []) := ⟨by decide +kernel⟩
theorem checked034 : checkEnumeration [] edges prune (state 34).1 (state 34).2 back input034=some [] := checked034_box.down
theorem evidence034 : EnumerationEvidence [] edges prune (state 34).1 (state 34).2 back := enumerationEvidence_of_checked checked034
#print axioms checked034
end C3Terminal06G06
