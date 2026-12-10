import C3Split01Data
namespace C3Part01G11
open CoveredContact C3Split01
open C3Meta01 (edges)
def input064 : List Char := encodedInput [(64,400574704885951347452028804599616403242134752405345482717767767607472687343705616687991301060473268212183118530078936873518485782406083),(64,406163708534497075728483222573331141262110404011304406141293330232603699969000590230387466809391516057262255362543093740079542680579159),(52,19525582977622062629388541190874413601952100396346435421024887497947178065732320199469952099976663942183033008)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked064_box : PLift (checkEnumeration targets edges prune (state 64).1 (state 64).2 back input064=some []) := ⟨by decide +kernel⟩
theorem checked064 : checkEnumeration targets edges prune (state 64).1 (state 64).2 back input064=some [] := checked064_box.down
theorem evidence064 : EnumerationEvidence targets edges prune (state 64).1 (state 64).2 back := enumerationEvidence_of_checked checked064
#print axioms checked064
def input065 : List Char := encodedInput [(36,4216389336038264513212701925327270236808811023913266312833924440099532841923)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked065_box : PLift (checkEnumeration targets edges prune (state 65).1 (state 65).2 back input065=some []) := ⟨by decide +kernel⟩
theorem checked065 : checkEnumeration targets edges prune (state 65).1 (state 65).2 back input065=some [] := checked065_box.down
theorem evidence065 : EnumerationEvidence targets edges prune (state 65).1 (state 65).2 back := enumerationEvidence_of_checked checked065
#print axioms checked065
def input066 : List Char := encodedInput [(36,4216389336038264513212701925327270236809491214801729111189062273643668415427)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked066_box : PLift (checkEnumeration targets edges prune (state 66).1 (state 66).2 back input066=some []) := ⟨by decide +kernel⟩
theorem checked066 : checkEnumeration targets edges prune (state 66).1 (state 66).2 back input066=some [] := checked066_box.down
theorem evidence066 : EnumerationEvidence targets edges prune (state 66).1 (state 66).2 back := enumerationEvidence_of_checked checked066
#print axioms checked066
def input067 : List Char := encodedInput [(36,4216389336038264513212701925327270236808811023913943311292908632437368300483)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked067_box : PLift (checkEnumeration targets edges prune (state 67).1 (state 67).2 back input067=some []) := ⟨by decide +kernel⟩
theorem checked067 : checkEnumeration targets edges prune (state 67).1 (state 67).2 back input067=some [] := checked067_box.down
theorem evidence067 : EnumerationEvidence targets edges prune (state 67).1 (state 67).2 back := enumerationEvidence_of_checked checked067
#print axioms checked067
def input068 : List Char := encodedInput [(64,515037496433403508360097666232342371661643142426771270184121904286083583276866000176021183818072482915051722200138432356297133343419331),(64,280397149905482286948538961873952155692808722843574149523664407105362463364833291720632921506948397390100173114427134994945291744242024),(64,470281414272636098313212811899586015750221596375663869828233068421516132441512350099687003300271513835302429583361693255490573199503666),(64,558721148127977213248604283172436191226316344094054976389833281466024154035535592655439004503447783909411546388306108370312045546990163),(64,412244489930543382861295705181998150962642999677852916630907892553659094850583847898058475303204828158488956670296230339035824009932129),(2,9545)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked068_box : PLift (checkEnumeration targets edges prune (state 68).1 (state 68).2 back input068=some []) := ⟨by decide +kernel⟩
theorem checked068 : checkEnumeration targets edges prune (state 68).1 (state 68).2 back input068=some [] := checked068_box.down
theorem evidence068 : EnumerationEvidence targets edges prune (state 68).1 (state 68).2 back := enumerationEvidence_of_checked checked068
#print axioms checked068
def input069 : List Char := encodedInput [(64,400574704885951347452028804599613743707588430992834612017081242248778344071506738131148727945915675661577918841682164533704965892088771),(26,3185259346103829495369386464359592199397647046680147434)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked069_box : PLift (checkEnumeration targets edges prune (state 69).1 (state 69).2 back input069=some []) := ⟨by decide +kernel⟩
theorem checked069 : checkEnumeration targets edges prune (state 69).1 (state 69).2 back input069=some [] := checked069_box.down
theorem evidence069 : EnumerationEvidence targets edges prune (state 69).1 (state 69).2 back := enumerationEvidence_of_checked checked069
#print axioms checked069
def input070 : List Char := encodedInput [(36,4216389336038264513212701925327270236808811023913261051169616982226586313667)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked070_box : PLift (checkEnumeration targets edges prune (state 70).1 (state 70).2 back input070=some []) := ⟨by decide +kernel⟩
theorem checked070 : checkEnumeration targets edges prune (state 70).1 (state 70).2 back input070=some [] := checked070_box.down
theorem evidence070 : EnumerationEvidence targets edges prune (state 70).1 (state 70).2 back := enumerationEvidence_of_checked checked070
#print axioms checked070
def input071 : List Char := encodedInput [(36,4216389336038264513212701925327270236808811023913261048575887661162530874307)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked071_box : PLift (checkEnumeration targets edges prune (state 71).1 (state 71).2 back input071=some []) := ⟨by decide +kernel⟩
theorem checked071 : checkEnumeration targets edges prune (state 71).1 (state 71).2 back input071=some [] := checked071_box.down
theorem evidence071 : EnumerationEvidence targets edges prune (state 71).1 (state 71).2 back := enumerationEvidence_of_checked checked071
#print axioms checked071
end C3Part01G11
