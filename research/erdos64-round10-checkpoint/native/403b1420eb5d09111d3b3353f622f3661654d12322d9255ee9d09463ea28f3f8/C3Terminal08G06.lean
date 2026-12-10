import C3Split08Data
namespace C3Terminal08G06
open CoveredContact C3Split08
open C3Meta08 (edges)
def input038 : List Char := encodedInput [(54,319915139652662239340893979819532193826341257064388139942499814700553746886438295295418781958238566461663360066499)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked038_box : PLift (checkEnumeration [] edges prune (state 38).1 (state 38).2 back input038=some []) := ⟨by decide +kernel⟩
theorem checked038 : checkEnumeration [] edges prune (state 38).1 (state 38).2 back input038=some [] := checked038_box.down
theorem evidence038 : EnumerationEvidence [] edges prune (state 38).1 (state 38).2 back := enumerationEvidence_of_checked checked038
#print axioms checked038
def input039 : List Char := encodedInput [(64,428296162456204297047077325296543552985880405596554284143992026524198920842024109312870750749153129104494707780638519908610429804094403),(8,37443478620498032)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked039_box : PLift (checkEnumeration [] edges prune (state 39).1 (state 39).2 back input039=some []) := ⟨by decide +kernel⟩
theorem checked039 : checkEnumeration [] edges prune (state 39).1 (state 39).2 back input039=some [] := checked039_box.down
theorem evidence039 : EnumerationEvidence [] edges prune (state 39).1 (state 39).2 back := enumerationEvidence_of_checked checked039
#print axioms checked039
def input040 : List Char := encodedInput [(64,555189568790760100353406597058712420108910312739045595962129621908087689894144491743220263238991500741943069428714454359501655841188803),(64,280397149734945411682313753796182905069421909733365414804572937031391793095111696265077120984542590928237787816753336921916967407118682),(64,577994776988259389377065600989263269461483917144123893304934627199353887003167510093774837972341797449357311941032510072928125271742898),(64,291835054050673649380196190789496074669524078555589450679330775306662272332482617124590836681893381848359987274362564669087503466126566),(64,480698683799346214769762590047613053912778262812370123525081897303398145034620469711764549564802791916010960702186393353547049464114356),(2,8513)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked040_box : PLift (checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some []) := ⟨by decide +kernel⟩
theorem checked040 : checkEnumeration [] edges prune (state 40).1 (state 40).2 back input040=some [] := checked040_box.down
theorem evidence040 : EnumerationEvidence [] edges prune (state 40).1 (state 40).2 back := enumerationEvidence_of_checked checked040
#print axioms checked040
def input041 : List Char := encodedInput [(64,634687587014931673003877861640094561093823163390983304201229070456717117732435355263538669750282332258439909427438156414922119371828163),(64,280397149734945411682314270396927115883322406411687847130447813504928453878541500951456875677914157718947637261597646599008793109145072),(14,164678160511136675583635560882)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked041_box : PLift (checkEnumeration [] edges prune (state 41).1 (state 41).2 back input041=some []) := ⟨by decide +kernel⟩
theorem checked041 : checkEnumeration [] edges prune (state 41).1 (state 41).2 back input041=some [] := checked041_box.down
theorem evidence041 : EnumerationEvidence [] edges prune (state 41).1 (state 41).2 back := enumerationEvidence_of_checked checked041
#print axioms checked041
def input042 : List Char := encodedInput [(18,44205457109871512303226090235125048259)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked042_box : PLift (checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some []) := ⟨by decide +kernel⟩
theorem checked042 : checkEnumeration [] edges prune (state 42).1 (state 42).2 back input042=some [] := checked042_box.down
theorem evidence042 : EnumerationEvidence [] edges prune (state 42).1 (state 42).2 back := enumerationEvidence_of_checked checked042
#print axioms checked042
end C3Terminal08G06
