import C3Split07
namespace C3Part07G01
open CoveredContact C3Split07
open C3Meta07 (edges)
def input008 : List Char := encodedInput [(36,3760584394042276305236230816994496495018511080122081353391103561204937532355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked008 : checkEnumeration targets edges prune (state 8).1 (state 8).2 back input008=some [] := by decide
theorem evidence008 : EnumerationEvidence targets edges prune (state 8).1 (state 8).2 back := enumerationEvidence_of_checked checked008
#print axioms checked008
def input009 : List Char := encodedInput [(18,44205464456253921944643435794967307203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked009 : checkEnumeration targets edges prune (state 9).1 (state 9).2 back input009=some [] := by decide
theorem evidence009 : EnumerationEvidence targets edges prune (state 9).1 (state 9).2 back := enumerationEvidence_of_checked checked009
#print axioms checked009
def input010 : List Char := encodedInput [(36,3760585019003375142282474177714526782521310608762874735665192930302921286595)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked010 : checkEnumeration targets edges prune (state 10).1 (state 10).2 back input010=some [] := by decide
theorem evidence010 : EnumerationEvidence targets edges prune (state 10).1 (state 10).2 back := enumerationEvidence_of_checked checked010
#print axioms checked010
def input011 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked011 : checkEnumeration targets edges prune (state 11).1 (state 11).2 back input011=some [] := by decide
theorem evidence011 : EnumerationEvidence targets edges prune (state 11).1 (state 11).2 back := enumerationEvidence_of_checked checked011
#print axioms checked011
def input012 : List Char := encodedInput [(36,3760490486892678494439106960246803710249096226552613804764595352084958421955)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked012 : checkEnumeration targets edges prune (state 12).1 (state 12).2 back input012=some [] := by decide
theorem evidence012 : EnumerationEvidence targets edges prune (state 12).1 (state 12).2 back := enumerationEvidence_of_checked checked012
#print axioms checked012
def input013 : List Char := encodedInput [(18,44205457109875585624641938280682365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked013 : checkEnumeration targets edges prune (state 13).1 (state 13).2 back input013=some [] := by decide
theorem evidence013 : EnumerationEvidence targets edges prune (state 13).1 (state 13).2 back := enumerationEvidence_of_checked checked013
#print axioms checked013
def input014 : List Char := encodedInput [(36,3760584394042276305236230816994496495018511080122081353391103561204937532355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked014 : checkEnumeration targets edges prune (state 14).1 (state 14).2 back input014=some [] := by decide
theorem evidence014 : EnumerationEvidence targets edges prune (state 14).1 (state 14).2 back := enumerationEvidence_of_checked checked014
#print axioms checked014
def input015 : List Char := encodedInput [(18,51583507168559399027610272955429053379)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked015 : checkEnumeration targets edges prune (state 15).1 (state 15).2 back input015=some [] := by decide
theorem evidence015 : EnumerationEvidence targets edges prune (state 15).1 (state 15).2 back := enumerationEvidence_of_checked checked015
#print axioms checked015
end C3Part07G01
