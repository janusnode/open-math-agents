import C3Split06Data
namespace C3Terminal06G28
open CoveredContact C3Split06
open C3Meta06 (edges)
def input140 : List Char := encodedInput [(18,49563416857990882771689397206905529283)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked140_box : PLift (checkEnumeration [] edges prune (state 140).1 (state 140).2 back input140=some []) := ⟨by decide +kernel⟩
theorem checked140 : checkEnumeration [] edges prune (state 140).1 (state 140).2 back input140=some [] := checked140_box.down
theorem evidence140 : EnumerationEvidence [] edges prune (state 140).1 (state 140).2 back := enumerationEvidence_of_checked checked140
#print axioms checked140
def input141 : List Char := encodedInput [(36,4216389200245190582931704939634140491714701929015650439864154841464104035267)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked141_box : PLift (checkEnumeration [] edges prune (state 141).1 (state 141).2 back input141=some []) := ⟨by decide +kernel⟩
theorem checked141 : checkEnumeration [] edges prune (state 141).1 (state 141).2 back input141=some [] := checked141_box.down
theorem evidence141 : EnumerationEvidence [] edges prune (state 141).1 (state 141).2 back := enumerationEvidence_of_checked checked141
#print axioms checked141
def input142 : List Char := encodedInput [(18,49563416857152625007131507035625759683)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked142_box : PLift (checkEnumeration [] edges prune (state 142).1 (state 142).2 back input142=some []) := ⟨by decide +kernel⟩
theorem checked142 : checkEnumeration [] edges prune (state 142).1 (state 142).2 back input142=some [] := checked142_box.down
theorem evidence142 : EnumerationEvidence [] edges prune (state 142).1 (state 142).2 back := enumerationEvidence_of_checked checked142
#print axioms checked142
def input143 : List Char := encodedInput [(36,3760584399773913548473874512724821921810695095815400581467571249352025056195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked143_box : PLift (checkEnumeration [] edges prune (state 143).1 (state 143).2 back input143=some []) := ⟨by decide +kernel⟩
theorem checked143 : checkEnumeration [] edges prune (state 143).1 (state 143).2 back input143=some [] := checked143_box.down
theorem evidence143 : EnumerationEvidence [] edges prune (state 143).1 (state 143).2 back := enumerationEvidence_of_checked checked143
#print axioms checked143
def input144 : List Char := encodedInput [(18,44205457177246582282156888570941154243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked144_box : PLift (checkEnumeration [] edges prune (state 144).1 (state 144).2 back input144=some []) := ⟨by decide +kernel⟩
theorem checked144 : checkEnumeration [] edges prune (state 144).1 (state 144).2 back input144=some [] := checked144_box.down
theorem evidence144 : EnumerationEvidence [] edges prune (state 144).1 (state 144).2 back := enumerationEvidence_of_checked checked144
#print axioms checked144
def input145 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked145_box : PLift (checkEnumeration [] edges prune (state 145).1 (state 145).2 back input145=some []) := ⟨by decide +kernel⟩
theorem checked145 : checkEnumeration [] edges prune (state 145).1 (state 145).2 back input145=some [] := checked145_box.down
theorem evidence145 : EnumerationEvidence [] edges prune (state 145).1 (state 145).2 back := enumerationEvidence_of_checked checked145
#print axioms checked145
def input146 : List Char := encodedInput [(54,319915139653940569928120179797891792940166015955524715723676305831522829667697797428764491886809051030196553786307)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked146_box : PLift (checkEnumeration [] edges prune (state 146).1 (state 146).2 back input146=some []) := ⟨by decide +kernel⟩
theorem checked146 : checkEnumeration [] edges prune (state 146).1 (state 146).2 back input146=some [] := checked146_box.down
theorem evidence146 : EnumerationEvidence [] edges prune (state 146).1 (state 146).2 back := enumerationEvidence_of_checked checked146
#print axioms checked146
def input147 : List Char := encodedInput [(64,635298529456663612305604847531690339940196927966240932672027677894243395288443380275123527777051714877331789973352939189740983643024323),(64,291835054050684058121924312637259088364968627953064261738263402771575874753587363011215699349907519556921977647663532799074982214316774),(64,328230644189931661468580067347717899239137341481967494426992661303176088537536396077646787408588232988584717582409523753311268762640963),(64,389123186392261884195274865482860445905093362077443671565940107074530418241726032021078223032963183932901736614353855172270213102100801),(64,406166503185408469885033689006128578403524705668835665935690345210286927591898469626066733696796436246173734842689350438255493633549125),(64,567157399053950466316528783499318686094057994091148973005265632047200480683636761053995257441332174282708339403878207452330037003196592),(64,280397149905482236142318184516132899817598814602563626210556645297784347588188518529572162987806278279331685166210857983096582909309668),(64,623508875932743338174032422509888585111101686613902832685221223903741085276649702364548478497392758608566983367229329905843963721472434),(64,479894495307834211889546449595782245276206972678377582160703807165110331896908065224980980604863952750683738588469459438376346369502188),(48,72738488880179716352340962232979881828625132115600023839136756460127284364174453323271643816869144915)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked147_box : PLift (checkEnumeration [] edges prune (state 147).1 (state 147).2 back input147=some []) := ⟨by decide +kernel⟩
theorem checked147 : checkEnumeration [] edges prune (state 147).1 (state 147).2 back input147=some [] := checked147_box.down
theorem evidence147 : EnumerationEvidence [] edges prune (state 147).1 (state 147).2 back := enumerationEvidence_of_checked checked147
#print axioms checked147
end C3Terminal06G28
