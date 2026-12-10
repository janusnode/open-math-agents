import C3Split07Data
namespace C3Terminal07G03
open CoveredContact C3Split07
open C3Meta07 (edges)
def input024 : List Char := encodedInput [(18,44204353236632969776282712522068075459)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked024_box : PLift (checkEnumeration [] edges prune (state 24).1 (state 24).2 back input024=some []) := ⟨by decide +kernel⟩
theorem checked024 : checkEnumeration [] edges prune (state 24).1 (state 24).2 back input024=some [] := checked024_box.down
theorem evidence024 : EnumerationEvidence [] edges prune (state 24).1 (state 24).2 back := enumerationEvidence_of_checked checked024
#print axioms checked024
def input025 : List Char := encodedInput [(36,3760490486892678494304247352650605490713561688230757614681630363980827206595)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked025_box : PLift (checkEnumeration [] edges prune (state 25).1 (state 25).2 back input025=some []) := ⟨by decide +kernel⟩
theorem checked025 : checkEnumeration [] edges prune (state 25).1 (state 25).2 back input025=some [] := checked025_box.down
theorem evidence025 : EnumerationEvidence [] edges prune (state 25).1 (state 25).2 back := enumerationEvidence_of_checked checked025
#print axioms checked025
def input026 : List Char := encodedInput [(64,623867275321980928830248772312309568161804217248190265397851292780856360934376008898681220387591489890529881710273693502335781895416771),(64,280397149734945411682314053822499954187312564305959052244516103355510772170082880298356767307185277198295769902624205231632132363656164),(64,316784386894269816558531882461851875505768691453112560120575935241550425299292910129218856543809649800352241847489180819020993138842034),(64,291835054050673649380196186675612739676313046906524616324717569274818102994077886736179902111627098300696900417890579725328681528220856),(64,412020984336017386537316541649336038467869736224291081271393561145277814836353059092758720929425124044337006100193735436545136730579523),(64,389123186392261884195273123451398284713739351798723297204637700367539784331792045802597748756016805233083602624379860450442724041090377),(64,377679701778866180321756587942034258211642528681214060487795002031903303180061242687352387591721584277065397828849324831606453084665840),(64,554823865309280519720095142490895758356405798102258202220307682319022674055149063396425225619507349327660262516499484742212064813786051),(26,3185259340234464343634058661298682460266824743255618018)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked026_box : PLift (checkEnumeration [] edges prune (state 26).1 (state 26).2 back input026=some []) := ⟨by decide +kernel⟩
theorem checked026 : checkEnumeration [] edges prune (state 26).1 (state 26).2 back input026=some [] := checked026_box.down
theorem evidence026 : EnumerationEvidence [] edges prune (state 26).1 (state 26).2 back := enumerationEvidence_of_checked checked026
#print axioms checked026
def input027 : List Char := encodedInput [(18,49563416857152678338254907147517961155)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked027_box : PLift (checkEnumeration [] edges prune (state 27).1 (state 27).2 back input027=some []) := ⟨by decide +kernel⟩
theorem checked027 : checkEnumeration [] edges prune (state 27).1 (state 27).2 back input027=some [] := checked027_box.down
theorem evidence027 : EnumerationEvidence [] edges prune (state 27).1 (state 27).2 back := enumerationEvidence_of_checked checked027
#print axioms checked027
def input028 : List Char := encodedInput [(36,4216389200210263593025916086016572411159068642658576491259705247222253495235)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked028_box : PLift (checkEnumeration [] edges prune (state 28).1 (state 28).2 back input028=some []) := ⟨by decide +kernel⟩
theorem checked028 : checkEnumeration [] edges prune (state 28).1 (state 28).2 back input028=some [] := checked028_box.down
theorem evidence028 : EnumerationEvidence [] edges prune (state 28).1 (state 28).2 back := enumerationEvidence_of_checked checked028
#print axioms checked028
def input029 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked029_box : PLift (checkEnumeration [] edges prune (state 29).1 (state 29).2 back input029=some []) := ⟨by decide +kernel⟩
theorem checked029 : checkEnumeration [] edges prune (state 29).1 (state 29).2 back input029=some [] := checked029_box.down
theorem evidence029 : EnumerationEvidence [] edges prune (state 29).1 (state 29).2 back := enumerationEvidence_of_checked checked029
#print axioms checked029
def input030 : List Char := encodedInput [(18,44205457172255834267332795680460383171)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked030_box : PLift (checkEnumeration [] edges prune (state 30).1 (state 30).2 back input030=some []) := ⟨by decide +kernel⟩
theorem checked030 : checkEnumeration [] edges prune (state 30).1 (state 30).2 back input030=some [] := checked030_box.down
theorem evidence030 : EnumerationEvidence [] edges prune (state 30).1 (state 30).2 back := enumerationEvidence_of_checked checked030
#print axioms checked030
def input031 : List Char := encodedInput [(54,319907150915878239258159485274137330446115425158564430004433548932386693751094938989027987139771308131941954102211)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked031_box : PLift (checkEnumeration [] edges prune (state 31).1 (state 31).2 back input031=some []) := ⟨by decide +kernel⟩
theorem checked031 : checkEnumeration [] edges prune (state 31).1 (state 31).2 back input031=some [] := checked031_box.down
theorem evidence031 : EnumerationEvidence [] edges prune (state 31).1 (state 31).2 back := enumerationEvidence_of_checked checked031
#print axioms checked031
end C3Terminal07G03
