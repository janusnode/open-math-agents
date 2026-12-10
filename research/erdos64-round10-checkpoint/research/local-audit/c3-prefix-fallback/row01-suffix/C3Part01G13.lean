import C3Split01Data
namespace C3Part01G13
open CoveredContact C3Split01
open C3Meta01 (edges)
def input075 : List Char := encodedInput [(64,611482044575696310829026353897135153951596177682606009931717441722244645584734888028680380823997998109959917805391377267230037471177667),(64,280397149905482286948540915230668904124784661198454932043997297916240378326643099730379991171114761312157510041523717739194916642102252),(64,317134731221397033810541678265388300840445717662155233697010400731770355359866064041206045444764954114889121067498084709951774257606962),(64,558721148127977213248604283243534648322008560953990424144197976632115162810194061358785630751804699705042787492971330900921736936578232),(64,412244489935666566619420131823875494599896975236583275659540069604313626333072022871945567655301641550416951161022406376564456483614049),(2,9545)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked075_box : PLift (checkEnumeration targets edges prune (state 75).1 (state 75).2 back input075=some []) := ⟨by decide +kernel⟩
theorem checked075 : checkEnumeration targets edges prune (state 75).1 (state 75).2 back input075=some [] := checked075_box.down
theorem evidence075 : EnumerationEvidence targets edges prune (state 75).1 (state 75).2 back := enumerationEvidence_of_checked checked075
#print axioms checked075
def input076 : List Char := encodedInput [(64,383762982850770696487838387557190439578141310509046304345059790642937082775749614016232385769584720746654576291164155679225879320074702),(64,497958206059190497337726157813571286368777417753522309646555756446955714883642454153460741861442096344304494242735242965684955917342791),(25,27901724109969502893586006506831195440164261021801271)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked076_box : PLift (checkEnumeration targets edges prune (state 76).1 (state 76).2 back input076=some []) := ⟨by decide +kernel⟩
theorem checked076 : checkEnumeration targets edges prune (state 76).1 (state 76).2 back input076=some [] := checked076_box.down
theorem evidence076 : EnumerationEvidence targets edges prune (state 76).1 (state 76).2 back := enumerationEvidence_of_checked checked076
#print axioms checked076
def input077 : List Char := encodedInput [(25,29038937812145405818815966268771017727939034489854164)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked077_box : PLift (checkEnumeration targets edges prune (state 77).1 (state 77).2 back input077=some []) := ⟨by decide +kernel⟩
theorem checked077 : checkEnumeration targets edges prune (state 77).1 (state 77).2 back input077=some [] := checked077_box.down
theorem evidence077 : EnumerationEvidence targets edges prune (state 77).1 (state 77).2 back := enumerationEvidence_of_checked checked077
#print axioms checked077
end C3Part01G13
