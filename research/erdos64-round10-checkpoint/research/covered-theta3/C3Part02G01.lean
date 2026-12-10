import C3Split02Data
namespace C3Part02G01
open CoveredContact C3Split02
open C3Meta02 (edges)
def input008 : List Char := encodedInput [(18,44204369525545444211004785281974674371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked008_box : PLift (checkEnumeration targets edges prune (state 8).1 (state 8).2 back input008=some []) := ⟨by decide +kernel⟩
theorem checked008 : checkEnumeration targets edges prune (state 8).1 (state 8).2 back input008=some [] := checked008_box.down
theorem evidence008 : EnumerationEvidence targets edges prune (state 8).1 (state 8).2 back := enumerationEvidence_of_checked checked008
#print axioms checked008
def input009 : List Char := encodedInput [(18,44885035453599087422952968905936397251)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked009_box : PLift (checkEnumeration targets edges prune (state 9).1 (state 9).2 back input009=some []) := ⟨by decide +kernel⟩
theorem checked009 : checkEnumeration targets edges prune (state 9).1 (state 9).2 back input009=some [] := checked009_box.down
theorem evidence009 : EnumerationEvidence targets edges prune (state 9).1 (state 9).2 back := enumerationEvidence_of_checked checked009
#print axioms checked009
def input010 : List Char := encodedInput [(18,44885035453599087422952968905936397251)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked010_box : PLift (checkEnumeration targets edges prune (state 10).1 (state 10).2 back input010=some []) := ⟨by decide +kernel⟩
theorem checked010 : checkEnumeration targets edges prune (state 10).1 (state 10).2 back input010=some [] := checked010_box.down
theorem evidence010 : EnumerationEvidence targets edges prune (state 10).1 (state 10).2 back := enumerationEvidence_of_checked checked010
#print axioms checked010
def input011 : List Char := encodedInput [(36,4216389200210259056239244886018566807831217820964593898999198870047348761539)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked011_box : PLift (checkEnumeration targets edges prune (state 11).1 (state 11).2 back input011=some []) := ⟨by decide +kernel⟩
theorem checked011 : checkEnumeration targets edges prune (state 11).1 (state 11).2 back input011=some [] := checked011_box.down
theorem evidence011 : EnumerationEvidence targets edges prune (state 11).1 (state 11).2 back := enumerationEvidence_of_checked checked011
#print axioms checked011
def input012 : List Char := encodedInput [(36,4216389200210259056239244886018566807831217820964593898999198870047348761539)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked012_box : PLift (checkEnumeration targets edges prune (state 12).1 (state 12).2 back input012=some []) := ⟨by decide +kernel⟩
theorem checked012 : checkEnumeration targets edges prune (state 12).1 (state 12).2 back input012=some [] := checked012_box.down
theorem evidence012 : EnumerationEvidence targets edges prune (state 12).1 (state 12).2 back := enumerationEvidence_of_checked checked012
#print axioms checked012
def input013 : List Char := encodedInput [(18,44885045594803889248788180879562040259)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked013_box : PLift (checkEnumeration targets edges prune (state 13).1 (state 13).2 back input013=some []) := ⟨by decide +kernel⟩
theorem checked013 : checkEnumeration targets edges prune (state 13).1 (state 13).2 back input013=some [] := checked013_box.down
theorem evidence013 : EnumerationEvidence targets edges prune (state 13).1 (state 13).2 back := enumerationEvidence_of_checked checked013
#print axioms checked013
def input014 : List Char := encodedInput [(18,44885045594803889248788180879562040259)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked014_box : PLift (checkEnumeration targets edges prune (state 14).1 (state 14).2 back input014=some []) := ⟨by decide +kernel⟩
theorem checked014 : checkEnumeration targets edges prune (state 14).1 (state 14).2 back input014=some [] := checked014_box.down
theorem evidence014 : EnumerationEvidence targets edges prune (state 14).1 (state 14).2 back := enumerationEvidence_of_checked checked014
#print axioms checked014
def input015 : List Char := encodedInput [(18,44205462225429886989414072216873345987)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked015_box : PLift (checkEnumeration targets edges prune (state 15).1 (state 15).2 back input015=some []) := ⟨by decide +kernel⟩
theorem checked015 : checkEnumeration targets edges prune (state 15).1 (state 15).2 back input015=some [] := checked015_box.down
theorem evidence015 : EnumerationEvidence targets edges prune (state 15).1 (state 15).2 back := enumerationEvidence_of_checked checked015
#print axioms checked015
end C3Part02G01
