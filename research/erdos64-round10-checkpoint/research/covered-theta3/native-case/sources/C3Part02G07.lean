import C3Split02Data
namespace C3Part02G07
open CoveredContact C3Split02
open C3Meta02 (edges)
def input056 : List Char := encodedInput [(18,44205457110261682441154639290853761987)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked056_box : PLift (checkEnumeration targets edges prune (state 56).1 (state 56).2 back input056=some []) := ⟨by decide +kernel⟩
theorem checked056 : checkEnumeration targets edges prune (state 56).1 (state 56).2 back input056=some [] := checked056_box.down
theorem evidence056 : EnumerationEvidence targets edges prune (state 56).1 (state 56).2 back := enumerationEvidence_of_checked checked056
#print axioms checked056
def input057 : List Char := encodedInput [(54,358690724226857410133752348575142381200688810439307416939810356367033253303795530872639589979500346750187437040579)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked057_box : PLift (checkEnumeration targets edges prune (state 57).1 (state 57).2 back input057=some []) := ⟨by decide +kernel⟩
theorem checked057 : checkEnumeration targets edges prune (state 57).1 (state 57).2 back input057=some [] := checked057_box.down
theorem evidence057 : EnumerationEvidence targets edges prune (state 57).1 (state 57).2 back := enumerationEvidence_of_checked checked057
#print axioms checked057
def input058 : List Char := encodedInput [(64,594402049942342684387957751903538125731957909955539688863302618619156333758853301879261041531716562298103845189871976917135595984923587),(64,280397149734945574498136716948675584353614766992064820656833361553548500752910886049812403727984947391463637215321928012969263217128809),(64,606601097974892439454191678939932626994018686223327501534144428398056384918640918567286924407658620874029163700630403365302850618124109),(64,291835054050673649390133679658925795064278707562115458351000050446505019198282183390971962683311890435933984797776276334030523049467064),(64,412244489930566592444260670587869613074043052259505950647295727762047152883307920771706346836446583258590197988184721359102832270519491),(2,9545)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked058_box : PLift (checkEnumeration targets edges prune (state 58).1 (state 58).2 back input058=some []) := ⟨by decide +kernel⟩
theorem checked058 : checkEnumeration targets edges prune (state 58).1 (state 58).2 back input058=some [] := checked058_box.down
theorem evidence058 : EnumerationEvidence targets edges prune (state 58).1 (state 58).2 back := enumerationEvidence_of_checked checked058
#print axioms checked058
def input059 : List Char := encodedInput [(18,44204353363000329080011779156170515395)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked059_box : PLift (checkEnumeration targets edges prune (state 59).1 (state 59).2 back input059=some []) := ⟨by decide +kernel⟩
theorem checked059 : checkEnumeration targets edges prune (state 59).1 (state 59).2 back input059=some [] := checked059_box.down
theorem evidence059 : EnumerationEvidence targets edges prune (state 59).1 (state 59).2 back := enumerationEvidence_of_checked checked059
#print axioms checked059
def input060 : List Char := encodedInput [(18,49563416857152667648004619937814160323)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked060_box : PLift (checkEnumeration targets edges prune (state 60).1 (state 60).2 back input060=some []) := ⟨by decide +kernel⟩
theorem checked060 : checkEnumeration targets edges prune (state 60).1 (state 60).2 back input060=some [] := checked060_box.down
theorem evidence060 : EnumerationEvidence targets edges prune (state 60).1 (state 60).2 back := enumerationEvidence_of_checked checked060
#print axioms checked060
def input061 : List Char := encodedInput [(18,51583507168559398925354354566121677763)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked061_box : PLift (checkEnumeration targets edges prune (state 61).1 (state 61).2 back input061=some []) := ⟨by decide +kernel⟩
theorem checked061 : checkEnumeration targets edges prune (state 61).1 (state 61).2 back input061=some [] := checked061_box.down
theorem evidence061 : EnumerationEvidence targets edges prune (state 61).1 (state 61).2 back := enumerationEvidence_of_checked checked061
#print axioms checked061
def input062 : List Char := encodedInput [(18,44885035453599087422952968905936397251)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked062_box : PLift (checkEnumeration targets edges prune (state 62).1 (state 62).2 back input062=some []) := ⟨by decide +kernel⟩
theorem checked062 : checkEnumeration targets edges prune (state 62).1 (state 62).2 back input062=some [] := checked062_box.down
theorem evidence062 : EnumerationEvidence targets edges prune (state 62).1 (state 62).2 back := enumerationEvidence_of_checked checked062
#print axioms checked062
def input063 : List Char := encodedInput [(64,509314356871195758268738782682563784150516801210976995359408932078302877580627232101892837850430129706430489757712798276463394699357123),(64,280397149734945413107581864114612501394525846333226943638546663402339236987756235827085954779256336470959535129244682235236077146534501),(32,15707274288081618127664717430567784917398435876777270688493538957746)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked063_box : PLift (checkEnumeration targets edges prune (state 63).1 (state 63).2 back input063=some []) := ⟨by decide +kernel⟩
theorem checked063 : checkEnumeration targets edges prune (state 63).1 (state 63).2 back input063=some [] := checked063_box.down
theorem evidence063 : EnumerationEvidence targets edges prune (state 63).1 (state 63).2 back := enumerationEvidence_of_checked checked063
#print axioms checked063
end C3Part02G07
