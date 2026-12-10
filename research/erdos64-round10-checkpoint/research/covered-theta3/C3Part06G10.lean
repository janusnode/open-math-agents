import C3Split06
namespace C3Part06G10
open CoveredContact C3Split06
open C3Meta06 (edges)
def input050 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked050 : checkEnumeration targets edges prune (state 50).1 (state 50).2 back input050=some [] := by decide
theorem evidence050 : EnumerationEvidence targets edges prune (state 50).1 (state 50).2 back := enumerationEvidence_of_checked checked050
#print axioms checked050
def input051 : List Char := encodedInput [(36,3760491738012446976857655788718307743698975159917415747325152913385369379779)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked051 : checkEnumeration targets edges prune (state 51).1 (state 51).2 back input051=some [] := by decide
theorem evidence051 : EnumerationEvidence targets edges prune (state 51).1 (state 51).2 back := enumerationEvidence_of_checked checked051
#print axioms checked051
def input052 : List Char := encodedInput [(36,3760584394057303175134401010965767696642928162765849589944884395517781222339)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked052 : checkEnumeration targets edges prune (state 52).1 (state 52).2 back input052=some [] := by decide
theorem evidence052 : EnumerationEvidence targets edges prune (state 52).1 (state 52).2 back := enumerationEvidence_of_checked checked052
#print axioms checked052
def input053 : List Char := encodedInput [(36,4216389200210263771083410693326465348876807460979311055286740837296144917443)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked053 : checkEnumeration targets edges prune (state 53).1 (state 53).2 back input053=some [] := by decide
theorem evidence053 : EnumerationEvidence targets edges prune (state 53).1 (state 53).2 back := enumerationEvidence_of_checked checked053
#print axioms checked053
def input054 : List Char := encodedInput [(36,4216389200210259056239581162930300275289025261439478270853276331447715374019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked054 : checkEnumeration targets edges prune (state 54).1 (state 54).2 back input054=some [] := by decide
theorem evidence054 : EnumerationEvidence targets edges prune (state 54).1 (state 54).2 back := enumerationEvidence_of_checked checked054
#print axioms checked054
def input055 : List Char := encodedInput [(18,49563416857152625007131506107912823747)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked055 : checkEnumeration targets edges prune (state 55).1 (state 55).2 back input055=some [] := by decide
theorem evidence055 : EnumerationEvidence targets edges prune (state 55).1 (state 55).2 back := enumerationEvidence_of_checked checked055
#print axioms checked055
def input056 : List Char := encodedInput [(36,4216389200210263771083410693326465348876807460979311055286740837296144917443)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked056 : checkEnumeration targets edges prune (state 56).1 (state 56).2 back input056=some [] := by decide
theorem evidence056 : EnumerationEvidence targets edges prune (state 56).1 (state 56).2 back := enumerationEvidence_of_checked checked056
#print axioms checked056
def input057 : List Char := encodedInput [(36,4216389200210259056238623353217259094752551294547509327613503360497282196419)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked057 : checkEnumeration targets edges prune (state 57).1 (state 57).2 back input057=some [] := by decide
theorem evidence057 : EnumerationEvidence targets edges prune (state 57).1 (state 57).2 back := enumerationEvidence_of_checked checked057
#print axioms checked057
end C3Part06G10
