import C3Split03Data
namespace C3Terminal03G07
open CoveredContact C3Split03
open C3Meta03 (edges)
def input056 : List Char := encodedInput [(18,44205457110281177550587545903707202499)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked056_box : PLift (checkEnumeration [] edges prune (state 56).1 (state 56).2 back input056=some []) := ⟨by decide +kernel⟩
theorem checked056 : checkEnumeration [] edges prune (state 56).1 (state 56).2 back input056=some [] := checked056_box.down
theorem evidence056 : EnumerationEvidence [] edges prune (state 56).1 (state 56).2 back := enumerationEvidence_of_checked checked056
#print axioms checked056
def input057 : List Char := encodedInput [(18,51583515153759968261241401231054496707)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked057_box : PLift (checkEnumeration [] edges prune (state 57).1 (state 57).2 back input057=some []) := ⟨by decide +kernel⟩
theorem checked057 : checkEnumeration [] edges prune (state 57).1 (state 57).2 back input057=some [] := checked057_box.down
theorem evidence057 : EnumerationEvidence [] edges prune (state 57).1 (state 57).2 back := enumerationEvidence_of_checked checked057
#print axioms checked057
def input058 : List Char := encodedInput [(64,303294955860373314629123527693185440471176208558976536486262191908429922414782370071901386896789384788667579111641947801031638214519747),(64,280397149905482286948529186315407277609718632902089105462924211263628009533352181289993581847921480467234320499395271505615544088995254),(64,428296163287715105832569452410623349417643141349363190185772889628530912836906017812525645056265592343591162798280774730887399163632050),(64,291835054050673647235985979647712434002002895279506887150334527825313908863152480202761647826203738729345072085796999843110016559244364),(64,481459467302087431087983535682962841031405787103834331684956693694884931625584337607351995278993102442180163576109534306243690423020852),(38,61611876316854052811322035183404939983721376241552930735070082404537663113716033)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked058_box : PLift (checkEnumeration [] edges prune (state 58).1 (state 58).2 back input058=some []) := ⟨by decide +kernel⟩
theorem checked058 : checkEnumeration [] edges prune (state 58).1 (state 58).2 back input058=some [] := checked058_box.down
theorem evidence058 : EnumerationEvidence [] edges prune (state 58).1 (state 58).2 back := enumerationEvidence_of_checked checked058
#print axioms checked058
def input059 : List Char := encodedInput [(18,44204353365495704268015446318822204355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked059_box : PLift (checkEnumeration [] edges prune (state 59).1 (state 59).2 back input059=some []) := ⟨by decide +kernel⟩
theorem checked059 : checkEnumeration [] edges prune (state 59).1 (state 59).2 back input059=some [] := checked059_box.down
theorem evidence059 : EnumerationEvidence [] edges prune (state 59).1 (state 59).2 back := enumerationEvidence_of_checked checked059
#print axioms checked059
def input060 : List Char := encodedInput [(18,49563416857152668837892233236071588803)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked060_box : PLift (checkEnumeration [] edges prune (state 60).1 (state 60).2 back input060=some []) := ⟨by decide +kernel⟩
theorem checked060 : checkEnumeration [] edges prune (state 60).1 (state 60).2 back input060=some [] := checked060_box.down
theorem evidence060 : EnumerationEvidence [] edges prune (state 60).1 (state 60).2 back := enumerationEvidence_of_checked checked060
#print axioms checked060
def input061 : List Char := encodedInput [(18,51583507168559398934650347146967802819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked061_box : PLift (checkEnumeration [] edges prune (state 61).1 (state 61).2 back input061=some []) := ⟨by decide +kernel⟩
theorem checked061 : checkEnumeration [] edges prune (state 61).1 (state 61).2 back input061=some [] := checked061_box.down
theorem evidence061 : EnumerationEvidence [] edges prune (state 61).1 (state 61).2 back := enumerationEvidence_of_checked checked061
#print axioms checked061
def input062 : List Char := encodedInput [(18,44885035456094461430365015351176782787)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked062_box : PLift (checkEnumeration [] edges prune (state 62).1 (state 62).2 back input062=some []) := ⟨by decide +kernel⟩
theorem checked062 : checkEnumeration [] edges prune (state 62).1 (state 62).2 back input062=some [] := checked062_box.down
theorem evidence062 : EnumerationEvidence [] edges prune (state 62).1 (state 62).2 back := enumerationEvidence_of_checked checked062
#print axioms checked062
def input063 : List Char := encodedInput [(64,600125189501079890643167830308819178637706192363440043935327357971957945211305684157124898939645762855262361751175907482509218616716227),(64,280397149734910280942281622023109196079927672323916212738702118608009081546247092327406684870060252665081379433203698330361897010738666),(32,14008918769116929254624218443360618944944093582660782598184160270770)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked063_box : PLift (checkEnumeration [] edges prune (state 63).1 (state 63).2 back input063=some []) := ⟨by decide +kernel⟩
theorem checked063 : checkEnumeration [] edges prune (state 63).1 (state 63).2 back input063=some [] := checked063_box.down
theorem evidence063 : EnumerationEvidence [] edges prune (state 63).1 (state 63).2 back := enumerationEvidence_of_checked checked063
#print axioms checked063
end C3Terminal03G07
