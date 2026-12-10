import C3Split09Data
namespace C3Terminal09G05
open CoveredContact C3Split09
open C3Meta09 (edges)
def input040 : List Char := encodedInput [(64,629577431191492528569488600772947320058828183007535084427671939261391765441491069622690485748336111971190604522084171805479910983347139),(24,194417656414613484436135744228356922973069302360410)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked040_box : PLift (checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some []) := ⟨by decide +kernel⟩
theorem checked040 : checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some [] := checked040_box.down
theorem evidence040 : EnumerationEvidence [] edges prune (state 40).1 (state 40).2 back := enumerationEvidence_of_checked checked040
#print axioms checked040
def input041 : List Char := encodedInput [(34,257347981941697428253460841454399764613803567933812891899338711448169411)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked041_box : PLift (checkEnumeration [] edges prune (state 41).1 (state 41).2 back input041=some []) := ⟨by decide +kernel⟩
theorem checked041 : checkEnumeration [] edges prune (state 41).1 (state 41).2 back input041=some [] := checked041_box.down
theorem evidence041 : EnumerationEvidence [] edges prune (state 41).1 (state 41).2 back := enumerationEvidence_of_checked checked041
#print axioms checked041
def input042 : List Char := encodedInput [(18,44205457109871511122634469517713744835)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked042_box : PLift (checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some []) := ⟨by decide +kernel⟩
theorem checked042 : checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some [] := checked042_box.down
theorem evidence042 : EnumerationEvidence [] edges prune (state 42).1 (state 42).2 back := enumerationEvidence_of_checked checked042
#print axioms checked042
end C3Terminal09G05
