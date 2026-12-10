import C3Split05Data
namespace C3Terminal05G05
open CoveredContact C3Split05
open C3Meta05 (edges)
def input012 : List Char := encodedInput [(64,584162994273782048405518832427884267207854027195030839724136884927596468335266911861492958388064224199324161564254602421412667903978435),(64,280397149734910276842612488052359340172016048394820476137474007498519157666144506072910285359300870536177208774594807881080901188066279),(64,428296994802913732943277503390676324752744931698915486919961145086141380213071856758779645756426901884657893433220728865710577191557554),(4,156394572)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked012_box : PLift (checkEnumeration [] edges prune (state 12).1 (state 12).2 back input012=some []) := ⟨by decide +kernel⟩
theorem checked012 : checkEnumeration [] edges prune (state 12).1 (state 12).2 back input012=some [] := checked012_box.down
theorem evidence012 : EnumerationEvidence [] edges prune (state 12).1 (state 12).2 back := enumerationEvidence_of_checked checked012
#print axioms checked012
def input013 : List Char := encodedInput [(64,584162994273782048405518832427884267207854027195011413035214627664707391278339023343885238500985888457727673339408527513961847820397507),(64,280397149734910276842612488052359340172016048394820476137474007498519157666144506072910285359300870536177208774594807881080901188066279),(64,428296994802913632074141640620809541318402275331264144730117618904480069128073855400767734306083093687976905163791028159712474493163954),(4,156394572)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked013_box : PLift (checkEnumeration [] edges prune (state 13).1 (state 13).2 back input013=some []) := ⟨by decide +kernel⟩
theorem checked013 : checkEnumeration [] edges prune (state 13).1 (state 13).2 back input013=some [] := checked013_box.down
theorem evidence013 : EnumerationEvidence [] edges prune (state 13).1 (state 13).2 back := enumerationEvidence_of_checked checked013
#print axioms checked013
def input014 : List Char := encodedInput [(64,316921998475641428979912957336275125333381272509047499334058684619380764519764671533528374414206418642041662256168405803045566135675843),(42,16538812065940008863741823850908472781972229852598668055336360116227632380514232805041590)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked014_box : PLift (checkEnumeration [] edges prune (state 14).1 (state 14).2 back input014=some []) := ⟨by decide +kernel⟩
theorem checked014 : checkEnumeration [] edges prune (state 14).1 (state 14).2 back input014=some [] := checked014_box.down
theorem evidence014 : EnumerationEvidence [] edges prune (state 14).1 (state 14).2 back := enumerationEvidence_of_checked checked014
#print axioms checked014
def input015 : List Char := encodedInput [(18,44204353235736266896602493062566650819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked015_box : PLift (checkEnumeration [] edges prune (state 15).1 (state 15).2 back input015=some []) := ⟨by decide +kernel⟩
theorem checked015 : checkEnumeration [] edges prune (state 15).1 (state 15).2 back input015=some [] := checked015_box.down
theorem evidence015 : EnumerationEvidence [] edges prune (state 15).1 (state 15).2 back := enumerationEvidence_of_checked checked015
#print axioms checked015
end C3Terminal05G05
