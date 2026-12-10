import C3Split07Data
namespace C3Terminal07G05
open CoveredContact C3Split07
open C3Meta07 (edges)
def input040 : List Char := encodedInput [(36,3760490486892678494304247352650605490713561688230757614680477442476220359619)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked040_box : PLift (checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some []) := ⟨by decide +kernel⟩
theorem checked040 : checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some [] := checked040_box.down
theorem evidence040 : EnumerationEvidence [] edges prune (state 40).1 (state 40).2 back := enumerationEvidence_of_checked checked040
#print axioms checked040
def input041 : List Char := encodedInput [(64,566897166576664200980939883196838679576592728361815010088806714218594591054997597032034207330453125180043734379515203644099371578698691),(64,280397149734910276840751051694003009813294572388568004097965675789452379610373756989509501350417760120259232975182707527737369189817316),(64,469657588451271517330415651911145933028855387355224226107845960461614977878155768036273100974236789484671660837591650426539454770502066),(64,291835054050684058121922684248868332897585788216544569250497465176687873441932508738773629842304123414909309365749885979131916588182099),(64,326174016442039145266360291706685587000469953137134421245848884458437212082012580576965972731634057220363018330240385428342741153882691),(56,5241358760605749071817718147570425934778391676993308967469377635645953066220066166466658828540185561109755384631976257)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked041_box : PLift (checkEnumeration [] edges prune (state 41).1 (state 41).2 back input041=some []) := ⟨by decide +kernel⟩
theorem checked041 : checkEnumeration [] edges prune (state 41).1 (state 41).2 back input041=some [] := checked041_box.down
theorem evidence041 : EnumerationEvidence [] edges prune (state 41).1 (state 41).2 back := enumerationEvidence_of_checked checked041
#print axioms checked041
def input042 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked042_box : PLift (checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some []) := ⟨by decide +kernel⟩
theorem checked042 : checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some [] := checked042_box.down
theorem evidence042 : EnumerationEvidence [] edges prune (state 42).1 (state 42).2 back := enumerationEvidence_of_checked checked042
#print axioms checked042
def input043 : List Char := encodedInput [(18,44204353236632969776282712522068075459)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked043_box : PLift (checkEnumeration [] edges prune (state 43).1 (state 43).2 back input043=some []) := ⟨by decide +kernel⟩
theorem checked043 : checkEnumeration [] edges prune (state 43).1 (state 43).2 back input043=some [] := checked043_box.down
theorem evidence043 : EnumerationEvidence [] edges prune (state 43).1 (state 43).2 back := enumerationEvidence_of_checked checked043
#print axioms checked043
def input044 : List Char := encodedInput [(18,44994849819224468662800883359767389123)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked044_box : PLift (checkEnumeration [] edges prune (state 44).1 (state 44).2 back input044=some []) := ⟨by decide +kernel⟩
theorem checked044 : checkEnumeration [] edges prune (state 44).1 (state 44).2 back input044=some [] := checked044_box.down
theorem evidence044 : EnumerationEvidence [] edges prune (state 44).1 (state 44).2 back := enumerationEvidence_of_checked checked044
#print axioms checked044
def input045 : List Char := encodedInput [(36,3760490486892678494304247352650605490718919647910663689050175475559940498371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked045_box : PLift (checkEnumeration [] edges prune (state 45).1 (state 45).2 back input045=some []) := ⟨by decide +kernel⟩
theorem checked045 : checkEnumeration [] edges prune (state 45).1 (state 45).2 back input045=some [] := checked045_box.down
theorem evidence045 : EnumerationEvidence [] edges prune (state 45).1 (state 45).2 back := enumerationEvidence_of_checked checked045
#print axioms checked045
def input046 : List Char := encodedInput [(18,44204353236632969776282712522068075459)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked046_box : PLift (checkEnumeration [] edges prune (state 46).1 (state 46).2 back input046=some []) := ⟨by decide +kernel⟩
theorem checked046 : checkEnumeration [] edges prune (state 46).1 (state 46).2 back input046=some [] := checked046_box.down
theorem evidence046 : EnumerationEvidence [] edges prune (state 46).1 (state 46).2 back := enumerationEvidence_of_checked checked046
#print axioms checked046
def input047 : List Char := encodedInput [(36,3760490486892678494304247352650605490713561688230757614514456745812834395075)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked047_box : PLift (checkEnumeration [] edges prune (state 47).1 (state 47).2 back input047=some []) := ⟨by decide +kernel⟩
theorem checked047 : checkEnumeration [] edges prune (state 47).1 (state 47).2 back input047=some [] := checked047_box.down
theorem evidence047 : EnumerationEvidence [] edges prune (state 47).1 (state 47).2 back := enumerationEvidence_of_checked checked047
#print axioms checked047
end C3Terminal07G05
