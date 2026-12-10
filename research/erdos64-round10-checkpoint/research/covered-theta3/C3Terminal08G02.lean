import C3Split08Data
namespace C3Terminal08G02
open CoveredContact C3Split08
open C3Meta08 (edges)
def input009 : List Char := encodedInput [(36,3760585073347808652372624925924539005660368386961525179977285387235621610435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked009_box : PLift (checkEnumeration [] edges prune (state 9).1 (state 9).2 back input009=some []) := ⟨by decide +kernel⟩
theorem checked009 : checkEnumeration [] edges prune (state 9).1 (state 9).2 back input009=some [] := checked009_box.down
theorem evidence009 : EnumerationEvidence [] edges prune (state 9).1 (state 9).2 back := enumerationEvidence_of_checked checked009
#print axioms checked009
def input010 : List Char := encodedInput [(18,44204353235736268085981736164605567939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked010_box : PLift (checkEnumeration [] edges prune (state 10).1 (state 10).2 back input010=some []) := ⟨by decide +kernel⟩
theorem checked010 : checkEnumeration [] edges prune (state 10).1 (state 10).2 back input010=some [] := checked010_box.down
theorem evidence010 : EnumerationEvidence [] edges prune (state 10).1 (state 10).2 back := enumerationEvidence_of_checked checked010
#print axioms checked010
def input011 : List Char := encodedInput [(36,3760491736738956016887334686013815134847092386098074458605009806863824069571)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked011_box : PLift (checkEnumeration [] edges prune (state 11).1 (state 11).2 back input011=some []) := ⟨by decide +kernel⟩
theorem checked011 : checkEnumeration [] edges prune (state 11).1 (state 11).2 back input011=some [] := checked011_box.down
theorem evidence011 : EnumerationEvidence [] edges prune (state 11).1 (state 11).2 back := enumerationEvidence_of_checked checked011
#print axioms checked011
def input012 : List Char := encodedInput [(64,646738171637818574944103108380072259479984437620715195631352261405191557140857164605450222851737770654957298655831523913887145301648323),(8,37443478620498032)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked012_box : PLift (checkEnumeration [] edges prune (state 12).1 (state 12).2 back input012=some []) := ⟨by decide +kernel⟩
theorem checked012 : checkEnumeration [] edges prune (state 12).1 (state 12).2 back input012=some [] := checked012_box.down
theorem evidence012 : EnumerationEvidence [] edges prune (state 12).1 (state 12).2 back := enumerationEvidence_of_checked checked012
#print axioms checked012
def input013 : List Char := encodedInput [(54,319907257241040639923862342767323542490162922740863471038636374545592972505511797334866255008335641538025510151107)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked013_box : PLift (checkEnumeration [] edges prune (state 13).1 (state 13).2 back input013=some []) := ⟨by decide +kernel⟩
theorem checked013 : checkEnumeration [] edges prune (state 13).1 (state 13).2 back input013=some [] := checked013_box.down
theorem evidence013 : EnumerationEvidence [] edges prune (state 13).1 (state 13).2 back := enumerationEvidence_of_checked checked013
#print axioms checked013
def input014 : List Char := encodedInput [(18,44204353235736268085981736164605567939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked014_box : PLift (checkEnumeration [] edges prune (state 14).1 (state 14).2 back input014=some []) := ⟨by decide +kernel⟩
theorem checked014 : checkEnumeration [] edges prune (state 14).1 (state 14).2 back input014=some [] := checked014_box.down
theorem evidence014 : EnumerationEvidence [] edges prune (state 14).1 (state 14).2 back := enumerationEvidence_of_checked checked014
#print axioms checked014
def input015 : List Char := encodedInput [(18,44204353235736268085981736164605567939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked015_box : PLift (checkEnumeration [] edges prune (state 15).1 (state 15).2 back input015=some []) := ⟨by decide +kernel⟩
theorem checked015 : checkEnumeration [] edges prune (state 15).1 (state 15).2 back input015=some [] := checked015_box.down
theorem evidence015 : EnumerationEvidence [] edges prune (state 15).1 (state 15).2 back := enumerationEvidence_of_checked checked015
#print axioms checked015
def input016 : List Char := encodedInput [(54,319915139653940569937506364146534151430514544520756909341905309818406755103954984857776728113696425248987376526275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked016_box : PLift (checkEnumeration [] edges prune (state 16).1 (state 16).2 back input016=some []) := ⟨by decide +kernel⟩
theorem checked016 : checkEnumeration [] edges prune (state 16).1 (state 16).2 back input016=some [] := checked016_box.down
theorem evidence016 : EnumerationEvidence [] edges prune (state 16).1 (state 16).2 back := enumerationEvidence_of_checked checked016
#print axioms checked016
end C3Terminal08G02
