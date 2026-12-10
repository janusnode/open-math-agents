import C3Split01Data
namespace C3Part01G04
open CoveredContact C3Split01
open C3Meta01 (edges)
def input020 : List Char := encodedInput [(64,400574704885951347452028804723465328505598614032329811064080462411943033878818931918733117202066163577354817247780210752365073303086019),(64,406163708543421331307151578659181997920552813049092773481491316062776109648173538433037593089346883881683243937189080297616288465185879),(52,19525590536760567479477751822242110520451539145757234683312194061778729676626812702625391412798555961628072112)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked020_box : PLift (checkEnumeration targets edges prune (state 20).1 (state 20).2 back input020=some []) := ⟨by decide +kernel⟩
theorem checked020 : checkEnumeration targets edges prune (state 20).1 (state 20).2 back input020=some [] := checked020_box.down
theorem evidence020 : EnumerationEvidence targets edges prune (state 20).1 (state 20).2 back := enumerationEvidence_of_checked checked020
#print axioms checked020
def input021 : List Char := encodedInput [(64,400574704885951347452028804723462668672014107590891528828090898189511394558726243260142615067174703854642562757035121653711892518806467),(26,3185260579245833015848013140507114499233629867896894919)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked021_box : PLift (checkEnumeration targets edges prune (state 21).1 (state 21).2 back input021=some []) := ⟨by decide +kernel⟩
theorem checked021 : checkEnumeration targets edges prune (state 21).1 (state 21).2 back input021=some [] := checked021_box.down
theorem evidence021 : EnumerationEvidence targets edges prune (state 21).1 (state 21).2 back := enumerationEvidence_of_checked checked021
#print axioms checked021
def input022 : List Char := encodedInput [(36,4216389200210710600293342458809958235716468124434127462223498667809569514435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked022_box : PLift (checkEnumeration targets edges prune (state 22).1 (state 22).2 back input022=some []) := ⟨by decide +kernel⟩
theorem checked022 : checkEnumeration targets edges prune (state 22).1 (state 22).2 back input022=some [] := checked022_box.down
theorem evidence022 : EnumerationEvidence targets edges prune (state 22).1 (state 22).2 back := enumerationEvidence_of_checked checked022
#print axioms checked022
def input023 : List Char := encodedInput [(18,49563416857157932881974917705532974019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked023_box : PLift (checkEnumeration targets edges prune (state 23).1 (state 23).2 back input023=some []) := ⟨by decide +kernel⟩
theorem checked023 : checkEnumeration targets edges prune (state 23).1 (state 23).2 back input023=some [] := checked023_box.down
theorem evidence023 : EnumerationEvidence targets edges prune (state 23).1 (state 23).2 back := enumerationEvidence_of_checked checked023
#print axioms checked023
def input024 : List Char := encodedInput [(36,4216389200210762428802621667393623381394961615646988705678926549513340298179)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked024_box : PLift (checkEnumeration targets edges prune (state 24).1 (state 24).2 back input024=some []) := ⟨by decide +kernel⟩
theorem checked024 : checkEnumeration targets edges prune (state 24).1 (state 24).2 back input024=some [] := checked024_box.down
theorem evidence024 : EnumerationEvidence targets edges prune (state 24).1 (state 24).2 back := enumerationEvidence_of_checked checked024
#print axioms checked024
def input025 : List Char := encodedInput [(36,3760584398503080743980506015483198346205750481671336821592964023207135650755)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked025_box : PLift (checkEnumeration targets edges prune (state 25).1 (state 25).2 back input025=some []) := ⟨by decide +kernel⟩
theorem checked025 : checkEnumeration targets edges prune (state 25).1 (state 25).2 back input025=some [] := checked025_box.down
theorem evidence025 : EnumerationEvidence targets edges prune (state 25).1 (state 25).2 back := enumerationEvidence_of_checked checked025
#print axioms checked025
def input026 : List Char := encodedInput [(18,49563416857152625174594489348057211843)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked026_box : PLift (checkEnumeration targets edges prune (state 26).1 (state 26).2 back input026=some []) := ⟨by decide +kernel⟩
theorem checked026 : checkEnumeration targets edges prune (state 26).1 (state 26).2 back input026=some [] := checked026_box.down
theorem evidence026 : EnumerationEvidence targets edges prune (state 26).1 (state 26).2 back := enumerationEvidence_of_checked checked026
#print axioms checked026
def input027 : List Char := encodedInput [(64,400574704885951347452028804723462668672014107590891528828090898189511394558726243260142615067174703854642562757035121653711892518806467),(26,3185260579245833015848013140507114499233629867896894919)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked027_box : PLift (checkEnumeration targets edges prune (state 27).1 (state 27).2 back input027=some []) := ⟨by decide +kernel⟩
theorem checked027 : checkEnumeration targets edges prune (state 27).1 (state 27).2 back input027=some [] := checked027_box.down
theorem evidence027 : EnumerationEvidence targets edges prune (state 27).1 (state 27).2 back := enumerationEvidence_of_checked checked027
#print axioms checked027
end C3Part01G04
