import C3Split02Data
namespace C3Part02G00
open CoveredContact C3Split02
open C3Meta02 (edges)
def input000 : List Char := encodedInput [(64,594402049942342684387957751903545264918323601706460840710571930535292846503874140874575017577925122231274328086293908870028581998963651),(64,280397149734945574498136716948675584353614766992064820656833361553548500752910886049812403799068572711779998478967030007035915518276969),(64,606601097974892439454191678939932627429760041551193158342728856456645016297592641128044089476855108869761987759881075569987116353185613),(64,446350390764638419884719545312851563689384472898658964427147682240977146299931485800463142522780927012337991292490828118895512544894187),(64,481414755633878575530502496039050582326229259504022573319052497885794798655917484260054834802904458246059240151484218795588626037451471),(64,508370164597009890311451625810106764256847109860153168029684433513502198838360499606721493165811101426165440671989844424425623530824001),(64,423467263451287617332499411154580254119692832735984088666861743146753068228445582828349024205196101367470654810812884180593662165117912),(36,3760584829225857683270320745428512296797637091435033927311637176621594321859)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked000_box : PLift (checkEnumeration targets edges prune (state 0).1 (state 0).2 back input000=some []) := ⟨by decide +kernel⟩
theorem checked000 : checkEnumeration targets edges prune (state 0).1 (state 0).2 back input000=some [] := checked000_box.down
theorem evidence000 : EnumerationEvidence targets edges prune (state 0).1 (state 0).2 back := enumerationEvidence_of_checked checked000
#print axioms checked000
def input001 : List Char := encodedInput [(18,44204369525545481989936648239136383939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked001_box : PLift (checkEnumeration targets edges prune (state 1).1 (state 1).2 back input001=some []) := ⟨by decide +kernel⟩
theorem checked001 : checkEnumeration targets edges prune (state 1).1 (state 1).2 back input001=some [] := checked001_box.down
theorem evidence001 : EnumerationEvidence targets edges prune (state 1).1 (state 1).2 back := enumerationEvidence_of_checked checked001
#print axioms checked001
def input002 : List Char := encodedInput [(18,44204369525545444211004785281974674371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked002_box : PLift (checkEnumeration targets edges prune (state 2).1 (state 2).2 back input002=some []) := ⟨by decide +kernel⟩
theorem checked002 : checkEnumeration targets edges prune (state 2).1 (state 2).2 back input002=some [] := checked002_box.down
theorem evidence002 : EnumerationEvidence targets edges prune (state 2).1 (state 2).2 back := enumerationEvidence_of_checked checked002
#print axioms checked002
def input003 : List Char := encodedInput [(64,594491410871931722610549955891422782415957707539057749080810446377812497736716951481357836978613139489768837958397482343505315316376515),(8,41981847056507495)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked003_box : PLift (checkEnumeration targets edges prune (state 3).1 (state 3).2 back input003=some []) := ⟨by decide +kernel⟩
theorem checked003 : checkEnumeration targets edges prune (state 3).1 (state 3).2 back input003=some [] := checked003_box.down
theorem evidence003 : EnumerationEvidence targets edges prune (state 3).1 (state 3).2 back := enumerationEvidence_of_checked checked003
#print axioms checked003
def input004 : List Char := encodedInput [(54,358690724226857410133752348575142381200516960025274874620425766390966587636175524468438433611178564350185132794819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked004_box : PLift (checkEnumeration targets edges prune (state 4).1 (state 4).2 back input004=some []) := ⟨by decide +kernel⟩
theorem checked004 : checkEnumeration targets edges prune (state 4).1 (state 4).2 back input004=some [] := checked004_box.down
theorem evidence004 : EnumerationEvidence targets edges prune (state 4).1 (state 4).2 back := enumerationEvidence_of_checked checked004
#print axioms checked004
def input005 : List Char := encodedInput [(18,51583507168559398925354354566121677763)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked005_box : PLift (checkEnumeration targets edges prune (state 5).1 (state 5).2 back input005=some []) := ⟨by decide +kernel⟩
theorem checked005 : checkEnumeration targets edges prune (state 5).1 (state 5).2 back input005=some [] := checked005_box.down
theorem evidence005 : EnumerationEvidence targets edges prune (state 5).1 (state 5).2 back := enumerationEvidence_of_checked checked005
#print axioms checked005
def input006 : List Char := encodedInput [(18,51583507168559398925354354566121677763)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked006_box : PLift (checkEnumeration targets edges prune (state 6).1 (state 6).2 back input006=some []) := ⟨by decide +kernel⟩
theorem checked006 : checkEnumeration targets edges prune (state 6).1 (state 6).2 back input006=some [] := checked006_box.down
theorem evidence006 : EnumerationEvidence targets edges prune (state 6).1 (state 6).2 back := enumerationEvidence_of_checked checked006
#print axioms checked006
def input007 : List Char := encodedInput [(54,358690724226857410133752348575142381200516960025274874620425766390966587636175524468438433611178564350185132794819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked007_box : PLift (checkEnumeration targets edges prune (state 7).1 (state 7).2 back input007=some []) := ⟨by decide +kernel⟩
theorem checked007 : checkEnumeration targets edges prune (state 7).1 (state 7).2 back input007=some [] := checked007_box.down
theorem evidence007 : EnumerationEvidence targets edges prune (state 7).1 (state 7).2 back := enumerationEvidence_of_checked checked007
#print axioms checked007
end C3Part02G00
