import C3Split06
namespace C3Part06G06
open CoveredContact C3Split06
open C3Meta06 (edges)
def input027 : List Char := encodedInput [(18,49563416857152680718030133744032818115)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked027 : checkEnumeration targets edges prune (state 27).1 (state 27).2 back input027=some [] := by decide
theorem evidence027 : EnumerationEvidence targets edges prune (state 27).1 (state 27).2 back := enumerationEvidence_of_checked checked027
#print axioms checked027
def input028 : List Char := encodedInput [(36,4216389200210263795462447052237027044863277541105818412940442431883974550467)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked028 : checkEnumeration targets edges prune (state 28).1 (state 28).2 back input028=some [] := by decide
theorem evidence028 : EnumerationEvidence targets edges prune (state 28).1 (state 28).2 back := enumerationEvidence_of_checked checked028
#print axioms checked028
def input029 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked029 : checkEnumeration targets edges prune (state 29).1 (state 29).2 back input029=some [] := by decide
theorem evidence029 : EnumerationEvidence targets edges prune (state 29).1 (state 29).2 back := enumerationEvidence_of_checked checked029
#print axioms checked029
def input030 : List Char := encodedInput [(18,44205457177246582282156888570941154243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked030 : checkEnumeration targets edges prune (state 30).1 (state 30).2 back input030=some [] := by decide
theorem evidence030 : EnumerationEvidence targets edges prune (state 30).1 (state 30).2 back := enumerationEvidence_of_checked checked030
#print axioms checked030
def input031 : List Char := encodedInput [(54,319907257241040639923923931276920530467471640342209642232972200824946644785041625452590006442862685337560640398275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked031 : checkEnumeration targets edges prune (state 31).1 (state 31).2 back input031=some [] := by decide
theorem evidence031 : EnumerationEvidence targets edges prune (state 31).1 (state 31).2 back := enumerationEvidence_of_checked checked031
#print axioms checked031
def input032 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked032 : checkEnumeration targets edges prune (state 32).1 (state 32).2 back input032=some [] := by decide
theorem evidence032 : EnumerationEvidence targets edges prune (state 32).1 (state 32).2 back := enumerationEvidence_of_checked checked032
#print axioms checked032
def input033 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked033 : checkEnumeration targets edges prune (state 33).1 (state 33).2 back input033=some [] := by decide
theorem evidence033 : EnumerationEvidence targets edges prune (state 33).1 (state 33).2 back := enumerationEvidence_of_checked checked033
#print axioms checked033
def input034 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked034 : checkEnumeration targets edges prune (state 34).1 (state 34).2 back input034=some [] := by decide
theorem evidence034 : EnumerationEvidence targets edges prune (state 34).1 (state 34).2 back := enumerationEvidence_of_checked checked034
#print axioms checked034
end C3Part06G06
