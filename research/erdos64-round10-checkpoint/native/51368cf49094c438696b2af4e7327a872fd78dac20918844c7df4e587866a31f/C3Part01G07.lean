import C3Split01Data
namespace C3Part01G07
open CoveredContact C3Split01
open C3Meta01 (edges)
def input044 : List Char := encodedInput [(36,4216389200210262766747133031457543135155858796681331791518632046794279494595)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked044_box : PLift (checkEnumeration targets edges prune (state 44).1 (state 44).2 back input044=some []) := ⟨by decide +kernel⟩
theorem checked044 : checkEnumeration targets edges prune (state 44).1 (state 44).2 back input044=some [] := checked044_box.down
theorem evidence044 : EnumerationEvidence targets edges prune (state 44).1 (state 44).2 back := enumerationEvidence_of_checked checked044
#print axioms checked044
def input045 : List Char := encodedInput [(18,49563416857152668623938138768531006403)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked045_box : PLift (checkEnumeration targets edges prune (state 45).1 (state 45).2 back input045=some []) := ⟨by decide +kernel⟩
theorem checked045 : checkEnumeration targets edges prune (state 45).1 (state 45).2 back input045=some [] := checked045_box.down
theorem evidence045 : EnumerationEvidence targets edges prune (state 45).1 (state 45).2 back := enumerationEvidence_of_checked checked045
#print axioms checked045
def input046 : List Char := encodedInput [(64,400574704885951347452028804723462668672014107590891528828090898189511394558726243260142615067174703854642562757035121653711892518806467),(26,3185260579245833015848013140507114499233629867896894919)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked046_box : PLift (checkEnumeration targets edges prune (state 46).1 (state 46).2 back input046=some []) := ⟨by decide +kernel⟩
theorem checked046 : checkEnumeration targets edges prune (state 46).1 (state 46).2 back input046=some [] := checked046_box.down
theorem evidence046 : EnumerationEvidence targets edges prune (state 46).1 (state 46).2 back := enumerationEvidence_of_checked checked046
#print axioms checked046
def input047 : List Char := encodedInput [(36,4216389200210762428802621667393623381389603043362044113612790806358338102211)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked047_box : PLift (checkEnumeration targets edges prune (state 47).1 (state 47).2 back input047=some []) := ⟨by decide +kernel⟩
theorem checked047 : checkEnumeration targets edges prune (state 47).1 (state 47).2 back input047=some [] := checked047_box.down
theorem evidence047 : EnumerationEvidence targets edges prune (state 47).1 (state 47).2 back := enumerationEvidence_of_checked checked047
#print axioms checked047
def input048 : List Char := encodedInput [(18,44885035460676139170977008094666351555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked048_box : PLift (checkEnumeration targets edges prune (state 48).1 (state 48).2 back input048=some []) := ⟨by decide +kernel⟩
theorem checked048 : checkEnumeration targets edges prune (state 48).1 (state 48).2 back input048=some [] := checked048_box.down
theorem evidence048 : EnumerationEvidence targets edges prune (state 48).1 (state 48).2 back := enumerationEvidence_of_checked checked048
#print axioms checked048
def input049 : List Char := encodedInput [(18,49563416857152625155844197429910709187)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked049_box : PLift (checkEnumeration targets edges prune (state 49).1 (state 49).2 back input049=some []) := ⟨by decide +kernel⟩
theorem checked049 : checkEnumeration targets edges prune (state 49).1 (state 49).2 back input049=some [] := checked049_box.down
theorem evidence049 : EnumerationEvidence targets edges prune (state 49).1 (state 49).2 back := enumerationEvidence_of_checked checked049
#print axioms checked049
def input050 : List Char := encodedInput [(18,49563416857152625155844197429910709187)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked050_box : PLift (checkEnumeration targets edges prune (state 50).1 (state 50).2 back input050=some []) := ⟨by decide +kernel⟩
theorem checked050 : checkEnumeration targets edges prune (state 50).1 (state 50).2 back input050=some [] := checked050_box.down
theorem evidence050 : EnumerationEvidence targets edges prune (state 50).1 (state 50).2 back := enumerationEvidence_of_checked checked050
#print axioms checked050
def input051 : List Char := encodedInput [(36,4216389200210738420408233692579103555935191780811683954886707471133461717955)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked051_box : PLift (checkEnumeration targets edges prune (state 51).1 (state 51).2 back input051=some []) := ⟨by decide +kernel⟩
theorem checked051 : checkEnumeration targets edges prune (state 51).1 (state 51).2 back input051=some [] := checked051_box.down
theorem evidence051 : EnumerationEvidence targets edges prune (state 51).1 (state 51).2 back := enumerationEvidence_of_checked checked051
#print axioms checked051
end C3Part01G07
