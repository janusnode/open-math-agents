import C3Split06
namespace C3Part06G14
open CoveredContact C3Split06
open C3Meta06 (edges)
def input070 : List Char := encodedInput [(18,44205457172253416415693566422110970819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked070 : checkEnumeration targets edges prune (state 70).1 (state 70).2 back input070=some [] := by decide
theorem evidence070 : EnumerationEvidence targets edges prune (state 70).1 (state 70).2 back := enumerationEvidence_of_checked checked070
#print axioms checked070
def input071 : List Char := encodedInput [(54,319915139653940689933898062104130058771215136809897926088403970818519197186800407218811018734187127679700198761411)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked071 : checkEnumeration targets edges prune (state 71).1 (state 71).2 back input071=some [] := by decide
theorem evidence071 : EnumerationEvidence targets edges prune (state 71).1 (state 71).2 back := enumerationEvidence_of_checked checked071
#print axioms checked071
def input072 : List Char := encodedInput [(18,44205457109876197242354608454226420675)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked072 : checkEnumeration targets edges prune (state 72).1 (state 72).2 back input072=some [] := by decide
theorem evidence072 : EnumerationEvidence targets edges prune (state 72).1 (state 72).2 back := enumerationEvidence_of_checked checked072
#print axioms checked072
def input073 : List Char := encodedInput [(18,44205457109871512654803601766174434243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked073 : checkEnumeration targets edges prune (state 73).1 (state 73).2 back input073=some [] := by decide
theorem evidence073 : EnumerationEvidence targets edges prune (state 73).1 (state 73).2 back := enumerationEvidence_of_checked checked073
#print axioms checked073
def input074 : List Char := encodedInput [(54,319907257241040639919837637108393551379044793369836666042846102822878434254965205414585402940402043601092491371459)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked074 : checkEnumeration targets edges prune (state 74).1 (state 74).2 back input074=some [] := by decide
theorem evidence074 : EnumerationEvidence targets edges prune (state 74).1 (state 74).2 back := enumerationEvidence_of_checked checked074
#print axioms checked074
def input075 : List Char := encodedInput [(36,4388239478350147237709072421304389533449341973503794178238657177654756402115)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked075 : checkEnumeration targets edges prune (state 75).1 (state 75).2 back input075=some [] := by decide
theorem evidence075 : EnumerationEvidence targets edges prune (state 75).1 (state 75).2 back := enumerationEvidence_of_checked checked075
#print axioms checked075
def input076 : List Char := encodedInput [(54,319915139652696144271496528319162105003985210252997163141209842087813538989110127807721168269501945275266879988675)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked076 : checkEnumeration targets edges prune (state 76).1 (state 76).2 back input076=some [] := by decide
theorem evidence076 : EnumerationEvidence targets edges prune (state 76).1 (state 76).2 back := enumerationEvidence_of_checked checked076
#print axioms checked076
def input077 : List Char := encodedInput [(54,319915139652662241885262391634334331219464887121833790494396021065460605138111872927908147751761971681711815926723)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked077 : checkEnumeration targets edges prune (state 77).1 (state 77).2 back input077=some [] := by decide
theorem evidence077 : EnumerationEvidence targets edges prune (state 77).1 (state 77).2 back := enumerationEvidence_of_checked checked077
#print axioms checked077
end C3Part06G14
