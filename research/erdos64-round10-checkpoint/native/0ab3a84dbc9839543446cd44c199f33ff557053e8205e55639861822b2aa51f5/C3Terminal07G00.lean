import C3Split07Data
namespace C3Terminal07G00
open CoveredContact C3Split07
open C3Meta07 (edges)
def input000 : List Char := encodedInput [(64,566545774015898358335220500111720170952191215147180903717913965464753151711760494944534771422719912674299843811848151694251716005080003),(64,297565520506087669143171480843925782612193468484412679335516203734669907214500000002558399680033564946045105124795436784628721506982884),(64,316787863692990428433288710760050334768869697236646020487629485776618193659222283518823492010865781018768308986290360873380537831381813),(64,291835054050673649380196186666330140558489747577494502729383049298379729798701679383420586534660285052606908186245914542345557229198520),(64,326174016443371507163028706571622741461469066378709399741721702724376143507701533375698899472016408960532725216812488996155609879159363),(64,389123186392261884195404010935813194797086467751182448202226272862711304575923787615838451073425986789103172728802631291802648765849921),(64,423467263451288072978505435963907020046629312591349803251226522506124712088453340527806783311999673974702307479120536017518574077261808),(64,635297830511443050204499035771464619764944947777965902498055681760688607517589724980277004636831681862509301330832278312296505007678403),(64,406163708534427487131309888781898409806262103248356814937593418487596715452962527422727442729009836687808712811474347430806938742862050),(64,566545735664075273000157783317401660122946568711862419921682748487492842522103676143729012624534926730973209300203588360350285330946224),(24,194412801527982442848758463214030911881520064895972)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked000_box : PLift (checkEnumeration [] edges prune (state 0).1 (state 0).2 back input000=some []) := ⟨by decide +kernel⟩
theorem checked000 : checkEnumeration [] edges prune (state 0).1 (state 0).2 back input000=some [] := checked000_box.down
theorem evidence000 : EnumerationEvidence [] edges prune (state 0).1 (state 0).2 back := enumerationEvidence_of_checked checked000
#print axioms checked000
def input001 : List Char := encodedInput [(18,44205457167262970632324377188923876291)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked001_box : PLift (checkEnumeration [] edges prune (state 1).1 (state 1).2 back input001=some []) := ⟨by decide +kernel⟩
theorem checked001 : checkEnumeration [] edges prune (state 1).1 (state 1).2 back input001=some [] := checked001_box.down
theorem evidence001 : EnumerationEvidence [] edges prune (state 1).1 (state 1).2 back := enumerationEvidence_of_checked checked001
#print axioms checked001
def input002 : List Char := encodedInput [(54,319915139653940672734926277019282542298995680955894410987771673518444935314320027550278440890366849020844527330243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked002_box : PLift (checkEnumeration [] edges prune (state 2).1 (state 2).2 back input002=some []) := ⟨by decide +kernel⟩
theorem checked002 : checkEnumeration [] edges prune (state 2).1 (state 2).2 back input002=some [] := checked002_box.down
theorem evidence002 : EnumerationEvidence [] edges prune (state 2).1 (state 2).2 back := enumerationEvidence_of_checked checked002
#print axioms checked002
def input003 : List Char := encodedInput [(18,44205457109875892634368195832031486915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked003_box : PLift (checkEnumeration [] edges prune (state 3).1 (state 3).2 back input003=some []) := ⟨by decide +kernel⟩
theorem checked003 : checkEnumeration [] edges prune (state 3).1 (state 3).2 back input003=some [] := checked003_box.down
theorem evidence003 : EnumerationEvidence [] edges prune (state 3).1 (state 3).2 back := enumerationEvidence_of_checked checked003
#print axioms checked003
def input004 : List Char := encodedInput [(18,44205457109871510278272092801273177027)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked004_box : PLift (checkEnumeration [] edges prune (state 4).1 (state 4).2 back input004=some []) := ⟨by decide +kernel⟩
theorem checked004 : checkEnumeration [] edges prune (state 4).1 (state 4).2 back input004=some [] := checked004_box.down
theorem evidence004 : EnumerationEvidence [] edges prune (state 4).1 (state 4).2 back := enumerationEvidence_of_checked checked004
#print axioms checked004
def input005 : List Char := encodedInput [(54,319907150915878239254073191105610351357516727908476133344837816897086843544553396300834633926897569560085847090115)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked005_box : PLift (checkEnumeration [] edges prune (state 5).1 (state 5).2 back input005=some []) := ⟨by decide +kernel⟩
theorem checked005 : checkEnumeration [] edges prune (state 5).1 (state 5).2 back input005=some [] := checked005_box.down
theorem evidence005 : EnumerationEvidence [] edges prune (state 5).1 (state 5).2 back := enumerationEvidence_of_checked checked005
#print axioms checked005
def input006 : List Char := encodedInput [(36,4388239478350147236129596314013830769776946870302408328691039431842924880835)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked006_box : PLift (checkEnumeration [] edges prune (state 6).1 (state 6).2 back input006=some []) := ⟨by decide +kernel⟩
theorem checked006 : checkEnumeration [] edges prune (state 6).1 (state 6).2 back input006=some [] := checked006_box.down
theorem evidence006 : EnumerationEvidence [] edges prune (state 6).1 (state 6).2 back := enumerationEvidence_of_checked checked006
#print axioms checked006
def input007 : List Char := encodedInput [(36,3760584394042649114862498902738422230223934229845870886841757272173485761475)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked007_box : PLift (checkEnumeration [] edges prune (state 7).1 (state 7).2 back input007=some []) := ⟨by decide +kernel⟩
theorem checked007 : checkEnumeration [] edges prune (state 7).1 (state 7).2 back input007=some [] := checked007_box.down
theorem evidence007 : EnumerationEvidence [] edges prune (state 7).1 (state 7).2 back := enumerationEvidence_of_checked checked007
#print axioms checked007
end C3Terminal07G00
