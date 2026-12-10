import C3Split02Data
namespace C3Part02G05
open CoveredContact C3Split02
open C3Meta02 (edges)
def input040 : List Char := encodedInput [(18,44204369525545444211004785281974674371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked040_box : PLift (checkEnumeration targets edges prune (state 40).1 (state 40).2 back input040=some []) := ⟨by decide +kernel⟩
theorem checked040 : checkEnumeration targets edges prune (state 40).1 (state 40).2 back input040=some [] := checked040_box.down
theorem evidence040 : EnumerationEvidence targets edges prune (state 40).1 (state 40).2 back := enumerationEvidence_of_checked checked040
#print axioms checked040
def input041 : List Char := encodedInput [(64,594491410871931722610549955891422782415957707539057749080810446377812497736716951481357836978613139489768837958397482343505315316376515),(8,41981847056507495)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked041_box : PLift (checkEnumeration targets edges prune (state 41).1 (state 41).2 back input041=some []) := ⟨by decide +kernel⟩
theorem checked041 : checkEnumeration targets edges prune (state 41).1 (state 41).2 back input041=some [] := checked041_box.down
theorem evidence041 : EnumerationEvidence targets edges prune (state 41).1 (state 41).2 back := enumerationEvidence_of_checked checked041
#print axioms checked041
def input042 : List Char := encodedInput [(54,358690724226857410133752348575142381200516960025274874620425766390966587636175524468438433611178564350185132794819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked042_box : PLift (checkEnumeration targets edges prune (state 42).1 (state 42).2 back input042=some []) := ⟨by decide +kernel⟩
theorem checked042 : checkEnumeration targets edges prune (state 42).1 (state 42).2 back input042=some [] := checked042_box.down
theorem evidence042 : EnumerationEvidence targets edges prune (state 42).1 (state 42).2 back := enumerationEvidence_of_checked checked042
#print axioms checked042
def input043 : List Char := encodedInput [(18,49563416857152665082163276616297096131)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked043_box : PLift (checkEnumeration targets edges prune (state 43).1 (state 43).2 back input043=some []) := ⟨by decide +kernel⟩
theorem checked043 : checkEnumeration targets edges prune (state 43).1 (state 43).2 back input043=some [] := checked043_box.down
theorem evidence043 : EnumerationEvidence targets edges prune (state 43).1 (state 43).2 back := enumerationEvidence_of_checked checked043
#print axioms checked043
def input044 : List Char := encodedInput [(18,49563416857152665082163276616297096131)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked044_box : PLift (checkEnumeration targets edges prune (state 44).1 (state 44).2 back input044=some []) := ⟨by decide +kernel⟩
theorem checked044 : checkEnumeration targets edges prune (state 44).1 (state 44).2 back input044=some [] := checked044_box.down
theorem evidence044 : EnumerationEvidence targets edges prune (state 44).1 (state 44).2 back := enumerationEvidence_of_checked checked044
#print axioms checked044
def input045 : List Char := encodedInput [(54,358690724226857700157062296779662776487314207341832580255302544613282740545850797382190707095794327896412289508291)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked045_box : PLift (checkEnumeration targets edges prune (state 45).1 (state 45).2 back input045=some []) := ⟨by decide +kernel⟩
theorem checked045 : checkEnumeration targets edges prune (state 45).1 (state 45).2 back input045=some [] := checked045_box.down
theorem evidence045 : EnumerationEvidence targets edges prune (state 45).1 (state 45).2 back := enumerationEvidence_of_checked checked045
#print axioms checked045
def input046 : List Char := encodedInput [(18,44204369525545444211004785281974674371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked046_box : PLift (checkEnumeration targets edges prune (state 46).1 (state 46).2 back input046=some []) := ⟨by decide +kernel⟩
theorem checked046 : checkEnumeration targets edges prune (state 46).1 (state 46).2 back input046=some [] := checked046_box.down
theorem evidence046 : EnumerationEvidence targets edges prune (state 46).1 (state 46).2 back := enumerationEvidence_of_checked checked046
#print axioms checked046
def input047 : List Char := encodedInput [(18,44885035453248498935264726445271606211)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked047_box : PLift (checkEnumeration targets edges prune (state 47).1 (state 47).2 back input047=some []) := ⟨by decide +kernel⟩
theorem checked047 : checkEnumeration targets edges prune (state 47).1 (state 47).2 back input047=some [] := checked047_box.down
theorem evidence047 : EnumerationEvidence targets edges prune (state 47).1 (state 47).2 back := enumerationEvidence_of_checked checked047
#print axioms checked047
end C3Part02G05
