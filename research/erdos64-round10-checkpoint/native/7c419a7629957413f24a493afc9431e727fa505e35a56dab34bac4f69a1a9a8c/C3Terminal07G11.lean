import C3Split07Data
namespace C3Terminal07G11
open CoveredContact C3Split07
open C3Meta07 (edges)
def input088 : List Char := encodedInput [(54,319915139653940638154549838881023604440527310285320317147923892605193350344142891135761457320563500425897958974403)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked088_box : PLift (checkEnumeration [] edges prune (state 88).1 (state 88).2 back input088=some []) := ⟨by decide +kernel⟩
theorem checked088 : checkEnumeration [] edges prune (state 88).1 (state 88).2 back input088=some [] := checked088_box.down
theorem evidence088 : EnumerationEvidence [] edges prune (state 88).1 (state 88).2 back := enumerationEvidence_of_checked checked088
#print axioms checked088
def input089 : List Char := encodedInput [(54,319915139653940569802964689411900967799832712859652521306335636473082668681844053531721682393190348054482037515203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked089_box : PLift (checkEnumeration [] edges prune (state 89).1 (state 89).2 back input089=some []) := ⟨by decide +kernel⟩
theorem checked089 : checkEnumeration [] edges prune (state 89).1 (state 89).2 back input089=some [] := checked089_box.down
theorem evidence089 : EnumerationEvidence [] edges prune (state 89).1 (state 89).2 back := enumerationEvidence_of_checked checked089
#print axioms checked089
def input090 : List Char := encodedInput [(18,49563416857159141807794532334707680195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked090_box : PLift (checkEnumeration [] edges prune (state 90).1 (state 90).2 back input090=some []) := ⟨by decide +kernel⟩
theorem checked090 : checkEnumeration [] edges prune (state 90).1 (state 90).2 back input090=some [] := checked090_box.down
theorem evidence090 : EnumerationEvidence [] edges prune (state 90).1 (state 90).2 back := enumerationEvidence_of_checked checked090
#print axioms checked090
def input091 : List Char := encodedInput [(64,623867158891515257741343536109370194965906514350930264264928702614239078481381313260215401901622185470960379830567771207139548807834563),(64,280397149734945411682314053822499954187312564305959052244516103354351494463395402787186085658443433079329372692454960614944677122939876),(64,316784386894269816558531882461851875505768691453029025358210228891500888437299498816232251103317826100540245813123426682103326301018546),(64,291835054050673649380196186675606720362318444057708743198588541580820651071804068615554858390918258110043102903608904722200641886248120),(64,412020985241957058198798646710919059726876251076777243456507635768354215799834998707582043197814958096192889328227649087559464488362563),(64,389123186392261884195273123451398284346349581620326763032693966906376820615808221963307435959606625564494935295780499861011140657079625),(64,377679701778866180295283365028831717490892548613930069962195860969734043924832636034163952164617507438222268263571494338258422902339525),(36,3760490486892678494175517727217870826611459434009518009332299787835968070595)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked091_box : PLift (checkEnumeration [] edges prune (state 91).1 (state 91).2 back input091=some []) := ⟨by decide +kernel⟩
theorem checked091 : checkEnumeration [] edges prune (state 91).1 (state 91).2 back input091=some [] := checked091_box.down
theorem evidence091 : EnumerationEvidence [] edges prune (state 91).1 (state 91).2 back := enumerationEvidence_of_checked checked091
#print axioms checked091
def input092 : List Char := encodedInput [(18,49563416857152625007130372339625894851)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked092_box : PLift (checkEnumeration [] edges prune (state 92).1 (state 92).2 back input092=some []) := ⟨by decide +kernel⟩
theorem checked092 : checkEnumeration [] edges prune (state 92).1 (state 92).2 back input092=some [] := checked092_box.down
theorem evidence092 : EnumerationEvidence [] edges prune (state 92).1 (state 92).2 back := enumerationEvidence_of_checked checked092
#print axioms checked092
def input093 : List Char := encodedInput [(36,4216389200210814147363569397495838470898793358099328727480703920522174145475)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked093_box : PLift (checkEnumeration [] edges prune (state 93).1 (state 93).2 back input093=some []) := ⟨by decide +kernel⟩
theorem checked093 : checkEnumeration [] edges prune (state 93).1 (state 93).2 back input093=some [] := checked093_box.down
theorem evidence093 : EnumerationEvidence [] edges prune (state 93).1 (state 93).2 back := enumerationEvidence_of_checked checked093
#print axioms checked093
def input094 : List Char := encodedInput [(18,49563416857152625007130372339625894851)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked094_box : PLift (checkEnumeration [] edges prune (state 94).1 (state 94).2 back input094=some []) := ⟨by decide +kernel⟩
theorem checked094 : checkEnumeration [] edges prune (state 94).1 (state 94).2 back input094=some [] := checked094_box.down
theorem evidence094 : EnumerationEvidence [] edges prune (state 94).1 (state 94).2 back := enumerationEvidence_of_checked checked094
#print axioms checked094
def input095 : List Char := encodedInput [(18,44205457172255834267332795680460383171)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked095_box : PLift (checkEnumeration [] edges prune (state 95).1 (state 95).2 back input095=some []) := ⟨by decide +kernel⟩
theorem checked095 : checkEnumeration [] edges prune (state 95).1 (state 95).2 back input095=some [] := checked095_box.down
theorem evidence095 : EnumerationEvidence [] edges prune (state 95).1 (state 95).2 back := enumerationEvidence_of_checked checked095
#print axioms checked095
end C3Terminal07G11
