import C3Split09Data
namespace C3Terminal09G02
open CoveredContact C3Split09
open C3Meta09 (edges)
def input016 : List Char := encodedInput [(54,319915139653940569870235288064064082917585394106725604850117222120709185490661544820965417721621422863338619806659)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked016_box : PLift (checkEnumeration [] edges prune (state 16).1 (state 16).2 back input016=some []) := ⟨by decide +kernel⟩
theorem checked016 : checkEnumeration [] edges prune (state 16).1 (state 16).2 back input016=some [] := checked016_box.down
theorem evidence016 : EnumerationEvidence [] edges prune (state 16).1 (state 16).2 back := enumerationEvidence_of_checked checked016
#print axioms checked016
def input017 : List Char := encodedInput [(64,629590414542257479064851568054209982252537145620598001459388679906992712352829784887849839144359691569082540512330531650675829067492291),(64,280397149734945411682376771415295425710242987885293818294774787399612326633998072232748713596866496760262643620938384222050415446733540),(64,577992056166842430712137548240309721449943908780582330699251732191608613806727664737400374663278792273886613728776885720219682127813042),(64,291835054050673647235956893542163303784105860871569290402291756840176566090680637176174552305610321599504102982648566043671212806134968),(64,326189959484663214577347258921299178950836167248858134966592897442290822066566821883494332422254621449036996347119874335809955864271540),(20,812047047947107062122656801759580960907585)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked017_box : PLift (checkEnumeration [] edges prune (state 17).1 (state 17).2 back input017=some []) := ⟨by decide +kernel⟩
theorem checked017 : checkEnumeration [] edges prune (state 17).1 (state 17).2 back input017=some [] := checked017_box.down
theorem evidence017 : EnumerationEvidence [] edges prune (state 17).1 (state 17).2 back := enumerationEvidence_of_checked checked017
#print axioms checked017
def input018 : List Char := encodedInput [(18,49563418453802921273663786634013582275)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked018_box : PLift (checkEnumeration [] edges prune (state 18).1 (state 18).2 back input018=some []) := ⟨by decide +kernel⟩
theorem checked018 : checkEnumeration [] edges prune (state 18).1 (state 18).2 back input018=some [] := checked018_box.down
theorem evidence018 : EnumerationEvidence [] edges prune (state 18).1 (state 18).2 back := enumerationEvidence_of_checked checked018
#print axioms checked018
def input019 : List Char := encodedInput [(36,4216389336038244545757823239975665866756589587766477058210190990712047936451)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked019_box : PLift (checkEnumeration [] edges prune (state 19).1 (state 19).2 back input019=some []) := ⟨by decide +kernel⟩
theorem checked019 : checkEnumeration [] edges prune (state 19).1 (state 19).2 back input019=some [] := checked019_box.down
theorem evidence019 : EnumerationEvidence [] edges prune (state 19).1 (state 19).2 back := enumerationEvidence_of_checked checked019
#print axioms checked019
def input020 : List Char := encodedInput [(18,44204353235736266896166743410339488707)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked020_box : PLift (checkEnumeration [] edges prune (state 20).1 (state 20).2 back input020=some []) := ⟨by decide +kernel⟩
theorem checked020 : checkEnumeration [] edges prune (state 20).1 (state 20).2 back input020=some [] := checked020_box.down
theorem evidence020 : EnumerationEvidence [] edges prune (state 20).1 (state 20).2 back := enumerationEvidence_of_checked checked020
#print axioms checked020
def input021 : List Char := encodedInput [(36,3760584399561630605075084861364626561564058151369312103169477138192131695555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked021_box : PLift (checkEnumeration [] edges prune (state 21).1 (state 21).2 back input021=some []) := ⟨by decide +kernel⟩
theorem checked021 : checkEnumeration [] edges prune (state 21).1 (state 21).2 back input021=some [] := checked021_box.down
theorem evidence021 : EnumerationEvidence [] edges prune (state 21).1 (state 21).2 back := enumerationEvidence_of_checked checked021
#print axioms checked021
def input022 : List Char := encodedInput [(18,44204353235736266896166743410339488707)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked022_box : PLift (checkEnumeration [] edges prune (state 22).1 (state 22).2 back input022=some []) := ⟨by decide +kernel⟩
theorem checked022 : checkEnumeration [] edges prune (state 22).1 (state 22).2 back input022=some [] := checked022_box.down
theorem evidence022 : EnumerationEvidence [] edges prune (state 22).1 (state 22).2 back := enumerationEvidence_of_checked checked022
#print axioms checked022
def input023 : List Char := encodedInput [(18,44204353235736266896166743410339488707)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked023_box : PLift (checkEnumeration [] edges prune (state 23).1 (state 23).2 back input023=some []) := ⟨by decide +kernel⟩
theorem checked023 : checkEnumeration [] edges prune (state 23).1 (state 23).2 back input023=some [] := checked023_box.down
theorem evidence023 : EnumerationEvidence [] edges prune (state 23).1 (state 23).2 back := enumerationEvidence_of_checked checked023
#print axioms checked023
end C3Terminal09G02
