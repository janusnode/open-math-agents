import C3Split07Data
namespace C3Terminal07G08
open CoveredContact C3Split07
open C3Meta07 (edges)
def input064 : List Char := encodedInput [(18,44204353365495685536581442426144302019)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked064_box : PLift (checkEnumeration [] edges prune (state 64).1 (state 64).2 back input064=some []) := ⟨by decide +kernel⟩
theorem checked064 : checkEnumeration [] edges prune (state 64).1 (state 64).2 back input064=some [] := checked064_box.down
theorem evidence064 : EnumerationEvidence [] edges prune (state 64).1 (state 64).2 back := enumerationEvidence_of_checked checked064
#print axioms checked064
def input065 : List Char := encodedInput [(18,51583508765602266084528633628939019203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked065_box : PLift (checkEnumeration [] edges prune (state 65).1 (state 65).2 back input065=some []) := ⟨by decide +kernel⟩
theorem checked065 : checkEnumeration [] edges prune (state 65).1 (state 65).2 back input065=some [] := checked065_box.down
theorem evidence065 : EnumerationEvidence [] edges prune (state 65).1 (state 65).2 back := enumerationEvidence_of_checked checked065
#print axioms checked065
def input066 : List Char := encodedInput [(18,44205464456253921944643435794967307203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked066_box : PLift (checkEnumeration [] edges prune (state 66).1 (state 66).2 back input066=some []) := ⟨by decide +kernel⟩
theorem checked066 : checkEnumeration [] edges prune (state 66).1 (state 66).2 back input066=some [] := checked066_box.down
theorem evidence066 : EnumerationEvidence [] edges prune (state 66).1 (state 66).2 back := enumerationEvidence_of_checked checked066
#print axioms checked066
def input067 : List Char := encodedInput [(18,44205457167262970632324377188923876291)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked067_box : PLift (checkEnumeration [] edges prune (state 67).1 (state 67).2 back input067=some []) := ⟨by decide +kernel⟩
theorem checked067 : checkEnumeration [] edges prune (state 67).1 (state 67).2 back input067=some [] := checked067_box.down
theorem evidence067 : EnumerationEvidence [] edges prune (state 67).1 (state 67).2 back := enumerationEvidence_of_checked checked067
#print axioms checked067
def input068 : List Char := encodedInput [(18,49563416857152625007130372339625894851)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked068_box : PLift (checkEnumeration [] edges prune (state 68).1 (state 68).2 back input068=some []) := ⟨by decide +kernel⟩
theorem checked068 : checkEnumeration [] edges prune (state 68).1 (state 68).2 back input068=some [] := checked068_box.down
theorem evidence068 : EnumerationEvidence [] edges prune (state 68).1 (state 68).2 back := enumerationEvidence_of_checked checked068
#print axioms checked068
def input069 : List Char := encodedInput [(64,566545774015898358335220500111720170952191215147180903717913965464758883354865271057933248758545279673445767941204807219173598142671811),(64,297565520506087669143171480843925782612193468484412679335516203734669907214500000002558399680033564946031477880842983318562631947525092),(64,316787863685884076768793538321317245207517408558490670145763462669308219110022421263032163096832415306143201573431774091457705399933749),(64,291835054050673649380196186666330140558489747577494502729383049298379659042005714571560773870985435086535193928603692298411433239010488),(64,326174016443371507163028706571622741461469066378709394643164429426869426617023921473152940816899191441996359738538907101982214025470531),(64,389123186392261884195404010935813194429696697572785914030282539401548340864258609770494174642534830243681379894481691248162321126711617),(64,423467263451343367147918368221296032682204203125703592689836453785093405716441834298535227118290469252659574073555840821818562744727493),(64,633390233761887929581109086812774178176958255378079850671500748759087737623022336398314998686301393563023133295163452322810944738304963),(64,406163708534427487131308272984601461409001315285706223873718565024397120161259937786090895583292850354993842014992091703848116231254242),(34,229522124444133208873017439405387623694547084595307495686785875722410160)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked069_box : PLift (checkEnumeration [] edges prune (state 69).1 (state 69).2 back input069=some []) := ⟨by decide +kernel⟩
theorem checked069 : checkEnumeration [] edges prune (state 69).1 (state 69).2 back input069=some [] := checked069_box.down
theorem evidence069 : EnumerationEvidence [] edges prune (state 69).1 (state 69).2 back := enumerationEvidence_of_checked checked069
#print axioms checked069
def input070 : List Char := encodedInput [(18,44205457167262970632324377188923876291)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked070_box : PLift (checkEnumeration [] edges prune (state 70).1 (state 70).2 back input070=some []) := ⟨by decide +kernel⟩
theorem checked070 : checkEnumeration [] edges prune (state 70).1 (state 70).2 back input070=some [] := checked070_box.down
theorem evidence070 : EnumerationEvidence [] edges prune (state 70).1 (state 70).2 back := enumerationEvidence_of_checked checked070
#print axioms checked070
def input071 : List Char := encodedInput [(54,319915139653940672712502584991792519461352630817883976190653520207941376183679757795115558362986516953618478539715)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked071_box : PLift (checkEnumeration [] edges prune (state 71).1 (state 71).2 back input071=some []) := ⟨by decide +kernel⟩
theorem checked071 : checkEnumeration [] edges prune (state 71).1 (state 71).2 back input071=some [] := checked071_box.down
theorem evidence071 : EnumerationEvidence [] edges prune (state 71).1 (state 71).2 back := enumerationEvidence_of_checked checked071
#print axioms checked071
end C3Terminal07G08
