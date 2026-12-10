import C3Split01Data
namespace C3Part01G08
open CoveredContact C3Split01
open C3Meta01 (edges)
def input052 : List Char := encodedInput [(18,49563416857158259905853856428464022467)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked052_box : PLift (checkEnumeration targets edges prune (state 52).1 (state 52).2 back input052=some []) := ⟨by decide +kernel⟩
theorem checked052 : checkEnumeration targets edges prune (state 52).1 (state 52).2 back input052=some [] := checked052_box.down
theorem evidence052 : EnumerationEvidence targets edges prune (state 52).1 (state 52).2 back := enumerationEvidence_of_checked checked052
#print axioms checked052
def input053 : List Char := encodedInput [(36,3760584394080440348318251845844700746807141810064650125093114870396468601795)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked053_box : PLift (checkEnumeration targets edges prune (state 53).1 (state 53).2 back input053=some []) := ⟨by decide +kernel⟩
theorem checked053 : checkEnumeration targets edges prune (state 53).1 (state 53).2 back input053=some [] := checked053_box.down
theorem evidence053 : EnumerationEvidence targets edges prune (state 53).1 (state 53).2 back := enumerationEvidence_of_checked checked053
#print axioms checked053
def input054 : List Char := encodedInput [(18,44205457110320126448746634020018463683)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked054_box : PLift (checkEnumeration targets edges prune (state 54).1 (state 54).2 back input054=some []) := ⟨by decide +kernel⟩
theorem checked054 : checkEnumeration targets edges prune (state 54).1 (state 54).2 back input054=some [] := checked054_box.down
theorem evidence054 : EnumerationEvidence targets edges prune (state 54).1 (state 54).2 back := enumerationEvidence_of_checked checked054
#print axioms checked054
def input055 : List Char := encodedInput [(18,49563416857152671198917405408951542723)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked055_box : PLift (checkEnumeration targets edges prune (state 55).1 (state 55).2 back input055=some []) := ⟨by decide +kernel⟩
theorem checked055 : checkEnumeration targets edges prune (state 55).1 (state 55).2 back input055=some [] := checked055_box.down
theorem evidence055 : EnumerationEvidence targets edges prune (state 55).1 (state 55).2 back := enumerationEvidence_of_checked checked055
#print axioms checked055
def input056 : List Char := encodedInput [(18,44205457110320167769453359129414083523)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked056_box : PLift (checkEnumeration targets edges prune (state 56).1 (state 56).2 back input056=some []) := ⟨by decide +kernel⟩
theorem checked056 : checkEnumeration targets edges prune (state 56).1 (state 56).2 back input056=some [] := checked056_box.down
theorem evidence056 : EnumerationEvidence targets edges prune (state 56).1 (state 56).2 back := enumerationEvidence_of_checked checked056
#print axioms checked056
def input057 : List Char := encodedInput [(18,51583515792576016390180194869886870467)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked057_box : PLift (checkEnumeration targets edges prune (state 57).1 (state 57).2 back input057=some []) := ⟨by decide +kernel⟩
theorem checked057 : checkEnumeration targets edges prune (state 57).1 (state 57).2 back input057=some [] := checked057_box.down
theorem evidence057 : EnumerationEvidence targets edges prune (state 57).1 (state 57).2 back := enumerationEvidence_of_checked checked057
#print axioms checked057
end C3Part01G08
