import C3Split02Data
namespace C3Part02G09
open CoveredContact C3Split02
open C3Meta02 (edges)
def input072 : List Char := encodedInput [(18,44885035453248498935264726445271606211)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked072_box : PLift (checkEnumeration targets edges prune (state 72).1 (state 72).2 back input072=some []) := ⟨by decide +kernel⟩
theorem checked072 : checkEnumeration targets edges prune (state 72).1 (state 72).2 back input072=some [] := checked072_box.down
theorem evidence072 : EnumerationEvidence targets edges prune (state 72).1 (state 72).2 back := enumerationEvidence_of_checked checked072
#print axioms checked072
def input073 : List Char := encodedInput [(36,4216389336038264527317544638585611683211770364477636381656901396205081994179)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked073_box : PLift (checkEnumeration targets edges prune (state 73).1 (state 73).2 back input073=some []) := ⟨by decide +kernel⟩
theorem checked073 : checkEnumeration targets edges prune (state 73).1 (state 73).2 back input073=some [] := checked073_box.down
theorem evidence073 : EnumerationEvidence targets edges prune (state 73).1 (state 73).2 back := enumerationEvidence_of_checked checked073
#print axioms checked073
def input074 : List Char := encodedInput [(64,594402049942342684387957751903538069957064427988735617364495827119811517253031217652265395005515336690883461739194465094498016666856387),(64,280397149734910276843761087074515814014908786808443571397730891409557344428321959739463335194118836018721049617818770495079718692199401),(14,164674048262564666428424772018)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked074_box : PLift (checkEnumeration targets edges prune (state 74).1 (state 74).2 back input074=some []) := ⟨by decide +kernel⟩
theorem checked074 : checkEnumeration targets edges prune (state 74).1 (state 74).2 back input074=some [] := checked074_box.down
theorem evidence074 : EnumerationEvidence targets edges prune (state 74).1 (state 74).2 back := enumerationEvidence_of_checked checked074
#print axioms checked074
def input075 : List Char := encodedInput [(34,257347973645645694350501553288140354063601889862177356446394897994099651)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked075_box : PLift (checkEnumeration targets edges prune (state 75).1 (state 75).2 back input075=some []) := ⟨by decide +kernel⟩
theorem checked075 : checkEnumeration targets edges prune (state 75).1 (state 75).2 back input075=some [] := checked075_box.down
theorem evidence075 : EnumerationEvidence targets edges prune (state 75).1 (state 75).2 back := enumerationEvidence_of_checked checked075
#print axioms checked075
def input076 : List Char := encodedInput [(42,26313082906140739856573577754013736246085298039845573834078379799384719455979711039806030)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked076_box : PLift (checkEnumeration targets edges prune (state 76).1 (state 76).2 back input076=some []) := ⟨by decide +kernel⟩
theorem checked076 : checkEnumeration targets edges prune (state 76).1 (state 76).2 back input076=some [] := checked076_box.down
theorem evidence076 : EnumerationEvidence targets edges prune (state 76).1 (state 76).2 back := enumerationEvidence_of_checked checked076
#print axioms checked076
def input077 : List Char := encodedInput [(18,44204353236727553962202095038451426243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked077_box : PLift (checkEnumeration targets edges prune (state 77).1 (state 77).2 back input077=some []) := ⟨by decide +kernel⟩
theorem checked077 : checkEnumeration targets edges prune (state 77).1 (state 77).2 back input077=some [] := checked077_box.down
theorem evidence077 : EnumerationEvidence targets edges prune (state 77).1 (state 77).2 back := enumerationEvidence_of_checked checked077
#print axioms checked077
end C3Part02G09
