import C3Split04Data
namespace C3Part04G05
open CoveredContact C3Split04
open C3Meta04 (edges)
def input040 : List Char := encodedInput [(34,229527882643179790245687520115147018927060996564078683622270397104008131)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked040_box : PLift (checkEnumeration targets edges prune (state 40).1 (state 40).2 back input040=some []) := ⟨by decide +kernel⟩
theorem checked040 : checkEnumeration targets edges prune (state 40).1 (state 40).2 back input040=some [] := checked040_box.down
theorem evidence040 : EnumerationEvidence targets edges prune (state 40).1 (state 40).2 back := enumerationEvidence_of_checked checked040
#print axioms checked040
def input041 : List Char := encodedInput [(18,49563418453803213986010328078477960131)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked041_box : PLift (checkEnumeration targets edges prune (state 41).1 (state 41).2 back input041=some []) := ⟨by decide +kernel⟩
theorem checked041 : checkEnumeration targets edges prune (state 41).1 (state 41).2 back input041=some [] := checked041_box.down
theorem evidence041 : EnumerationEvidence targets edges prune (state 41).1 (state 41).2 back := enumerationEvidence_of_checked checked041
#print axioms checked041
def input042 : List Char := encodedInput [(34,229527856315106873106390845635640098009452916840304833484992583526263747)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked042_box : PLift (checkEnumeration targets edges prune (state 42).1 (state 42).2 back input042=some []) := ⟨by decide +kernel⟩
theorem checked042 : checkEnumeration targets edges prune (state 42).1 (state 42).2 back input042=some [] := checked042_box.down
theorem evidence042 : EnumerationEvidence targets edges prune (state 42).1 (state 42).2 back := enumerationEvidence_of_checked checked042
#print axioms checked042
def input043 : List Char := encodedInput [(34,229527856083707794733096245957597556712325502077107602380270415242865603)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked043_box : PLift (checkEnumeration targets edges prune (state 43).1 (state 43).2 back input043=some []) := ⟨by decide +kernel⟩
theorem checked043 : checkEnumeration targets edges prune (state 43).1 (state 43).2 back input043=some [] := checked043_box.down
theorem evidence043 : EnumerationEvidence targets edges prune (state 43).1 (state 43).2 back := enumerationEvidence_of_checked checked043
#print axioms checked043
end C3Part04G05
