import C3Split06Data
namespace C3Terminal06G10
open CoveredContact C3Split06
open C3Meta06 (edges)
def input050 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked050_box : PLift (checkEnumeration [] edges prune (state 50).1 (state 50).2 back input050=some []) := ⟨by decide +kernel⟩
theorem checked050 : checkEnumeration [] edges prune (state 50).1 (state 50).2 back input050=some [] := checked050_box.down
theorem evidence050 : EnumerationEvidence [] edges prune (state 50).1 (state 50).2 back := enumerationEvidence_of_checked checked050
#print axioms checked050
def input051 : List Char := encodedInput [(36,3760491738012446976857655788718307743698975159917415747325152913385369379779)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked051_box : PLift (checkEnumeration [] edges prune (state 51).1 (state 51).2 back input051=some []) := ⟨by decide +kernel⟩
theorem checked051 : checkEnumeration [] edges prune (state 51).1 (state 51).2 back input051=some [] := checked051_box.down
theorem evidence051 : EnumerationEvidence [] edges prune (state 51).1 (state 51).2 back := enumerationEvidence_of_checked checked051
#print axioms checked051
def input052 : List Char := encodedInput [(36,3760584394057303175134401010965767696642928162765849589944884395517781222339)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked052_box : PLift (checkEnumeration [] edges prune (state 52).1 (state 52).2 back input052=some []) := ⟨by decide +kernel⟩
theorem checked052 : checkEnumeration [] edges prune (state 52).1 (state 52).2 back input052=some [] := checked052_box.down
theorem evidence052 : EnumerationEvidence [] edges prune (state 52).1 (state 52).2 back := enumerationEvidence_of_checked checked052
#print axioms checked052
def input053 : List Char := encodedInput [(36,4216389200210263771083410693326465348876807460979311055286740837296144917443)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked053_box : PLift (checkEnumeration [] edges prune (state 53).1 (state 53).2 back input053=some []) := ⟨by decide +kernel⟩
theorem checked053 : checkEnumeration [] edges prune (state 53).1 (state 53).2 back input053=some [] := checked053_box.down
theorem evidence053 : EnumerationEvidence [] edges prune (state 53).1 (state 53).2 back := enumerationEvidence_of_checked checked053
#print axioms checked053
def input054 : List Char := encodedInput [(36,4216389200210259056239581162930300275289025261439478270853276331447715374019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked054_box : PLift (checkEnumeration [] edges prune (state 54).1 (state 54).2 back input054=some []) := ⟨by decide +kernel⟩
theorem checked054 : checkEnumeration [] edges prune (state 54).1 (state 54).2 back input054=some [] := checked054_box.down
theorem evidence054 : EnumerationEvidence [] edges prune (state 54).1 (state 54).2 back := enumerationEvidence_of_checked checked054
#print axioms checked054
def input055 : List Char := encodedInput [(18,49563416857152625007131506107912823747)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked055_box : PLift (checkEnumeration [] edges prune (state 55).1 (state 55).2 back input055=some []) := ⟨by decide +kernel⟩
theorem checked055 : checkEnumeration [] edges prune (state 55).1 (state 55).2 back input055=some [] := checked055_box.down
theorem evidence055 : EnumerationEvidence [] edges prune (state 55).1 (state 55).2 back := enumerationEvidence_of_checked checked055
#print axioms checked055
def input056 : List Char := encodedInput [(36,4216389200210263771083410693326465348876807460979311055286740837296144917443)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked056_box : PLift (checkEnumeration [] edges prune (state 56).1 (state 56).2 back input056=some []) := ⟨by decide +kernel⟩
theorem checked056 : checkEnumeration [] edges prune (state 56).1 (state 56).2 back input056=some [] := checked056_box.down
theorem evidence056 : EnumerationEvidence [] edges prune (state 56).1 (state 56).2 back := enumerationEvidence_of_checked checked056
#print axioms checked056
def input057 : List Char := encodedInput [(36,4216389200210259056238623353217259094752551294547509327613503360497282196419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked057_box : PLift (checkEnumeration [] edges prune (state 57).1 (state 57).2 back input057=some []) := ⟨by decide +kernel⟩
theorem checked057 : checkEnumeration [] edges prune (state 57).1 (state 57).2 back input057=some [] := checked057_box.down
theorem evidence057 : EnumerationEvidence [] edges prune (state 57).1 (state 57).2 back := enumerationEvidence_of_checked checked057
#print axioms checked057
end C3Terminal06G10
