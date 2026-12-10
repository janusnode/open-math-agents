import C3Split07Data
namespace C3Terminal07G01
open CoveredContact C3Split07
open C3Meta07 (edges)
def input008 : List Char := encodedInput [(36,3760584394042276305236230816994496495018511080122081353391103561204937532355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked008_box : PLift (checkEnumeration [] edges prune (state 8).1 (state 8).2 back input008=some []) := ⟨by decide +kernel⟩
theorem checked008 : checkEnumeration [] edges prune (state 8).1 (state 8).2 back input008=some [] := checked008_box.down
theorem evidence008 : EnumerationEvidence [] edges prune (state 8).1 (state 8).2 back := enumerationEvidence_of_checked checked008
#print axioms checked008
def input009 : List Char := encodedInput [(18,44205464456253921944643435794967307203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked009_box : PLift (checkEnumeration [] edges prune (state 9).1 (state 9).2 back input009=some []) := ⟨by decide +kernel⟩
theorem checked009 : checkEnumeration [] edges prune (state 9).1 (state 9).2 back input009=some [] := checked009_box.down
theorem evidence009 : EnumerationEvidence [] edges prune (state 9).1 (state 9).2 back := enumerationEvidence_of_checked checked009
#print axioms checked009
def input010 : List Char := encodedInput [(36,3760585019003375142282474177714526782521310608762874735665192930302921286595)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked010_box : PLift (checkEnumeration [] edges prune (state 10).1 (state 10).2 back input010=some []) := ⟨by decide +kernel⟩
theorem checked010 : checkEnumeration [] edges prune (state 10).1 (state 10).2 back input010=some [] := checked010_box.down
theorem evidence010 : EnumerationEvidence [] edges prune (state 10).1 (state 10).2 back := enumerationEvidence_of_checked checked010
#print axioms checked010
def input011 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked011_box : PLift (checkEnumeration [] edges prune (state 11).1 (state 11).2 back input011=some []) := ⟨by decide +kernel⟩
theorem checked011 : checkEnumeration [] edges prune (state 11).1 (state 11).2 back input011=some [] := checked011_box.down
theorem evidence011 : EnumerationEvidence [] edges prune (state 11).1 (state 11).2 back := enumerationEvidence_of_checked checked011
#print axioms checked011
def input012 : List Char := encodedInput [(36,3760490486892678494439106960246803710249096226552613804764595352084958421955)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked012_box : PLift (checkEnumeration [] edges prune (state 12).1 (state 12).2 back input012=some []) := ⟨by decide +kernel⟩
theorem checked012 : checkEnumeration [] edges prune (state 12).1 (state 12).2 back input012=some [] := checked012_box.down
theorem evidence012 : EnumerationEvidence [] edges prune (state 12).1 (state 12).2 back := enumerationEvidence_of_checked checked012
#print axioms checked012
def input013 : List Char := encodedInput [(18,44205457109875585624641938280682365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked013_box : PLift (checkEnumeration [] edges prune (state 13).1 (state 13).2 back input013=some []) := ⟨by decide +kernel⟩
theorem checked013 : checkEnumeration [] edges prune (state 13).1 (state 13).2 back input013=some [] := checked013_box.down
theorem evidence013 : EnumerationEvidence [] edges prune (state 13).1 (state 13).2 back := enumerationEvidence_of_checked checked013
#print axioms checked013
def input014 : List Char := encodedInput [(36,3760584394042276305236230816994496495018511080122081353391103561204937532355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked014_box : PLift (checkEnumeration [] edges prune (state 14).1 (state 14).2 back input014=some []) := ⟨by decide +kernel⟩
theorem checked014 : checkEnumeration [] edges prune (state 14).1 (state 14).2 back input014=some [] := checked014_box.down
theorem evidence014 : EnumerationEvidence [] edges prune (state 14).1 (state 14).2 back := enumerationEvidence_of_checked checked014
#print axioms checked014
def input015 : List Char := encodedInput [(18,51583507168559399027610272955429053379)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked015_box : PLift (checkEnumeration [] edges prune (state 15).1 (state 15).2 back input015=some []) := ⟨by decide +kernel⟩
theorem checked015 : checkEnumeration [] edges prune (state 15).1 (state 15).2 back input015=some [] := checked015_box.down
theorem evidence015 : EnumerationEvidence [] edges prune (state 15).1 (state 15).2 back := enumerationEvidence_of_checked checked015
#print axioms checked015
end C3Terminal07G01
