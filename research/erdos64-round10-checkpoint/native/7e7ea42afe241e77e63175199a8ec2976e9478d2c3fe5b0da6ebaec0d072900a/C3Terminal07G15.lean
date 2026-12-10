import C3Split07Data
namespace C3Terminal07G15
open CoveredContact C3Split07
open C3Meta07 (edges)
def input120 : List Char := encodedInput [(18,44205457167262970632324377188923876291)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked120_box : PLift (checkEnumeration [] edges prune (state 120).1 (state 120).2 back input120=some []) := ⟨by decide +kernel⟩
theorem checked120 : checkEnumeration [] edges prune (state 120).1 (state 120).2 back input120=some [] := checked120_box.down
theorem evidence120 : EnumerationEvidence [] edges prune (state 120).1 (state 120).2 back := enumerationEvidence_of_checked checked120
#print axioms checked120
def input121 : List Char := encodedInput [(18,49563416857152625007130372339625894851)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked121_box : PLift (checkEnumeration [] edges prune (state 121).1 (state 121).2 back input121=some []) := ⟨by decide +kernel⟩
theorem checked121 : checkEnumeration [] edges prune (state 121).1 (state 121).2 back input121=some [] := checked121_box.down
theorem evidence121 : EnumerationEvidence [] edges prune (state 121).1 (state 121).2 back := enumerationEvidence_of_checked checked121
#print axioms checked121
def input122 : List Char := encodedInput [(64,566545774015898358335220500111720170952191215147180903717913965464758883353947912421578258291962324724100709144515695141752813285813187),(64,280397149905482236154689029234189758965589433374419359603367516854358292555214582797041143906363116699144403073118028682927300898855908),(64,469657609984535758327693426711026593800013719780377816003204859839145046536714462779989150267650418700625484356146242825741653068798386),(64,291835054050673649380196186674872084086884124276645902130562091857596777676784020707404336445309055294390766156702245730677560632699475),(64,412021041808538446371331279166594864147393200553029860208583947709316975763704173292079348171876226618597277512096306466291305659641027),(20,812047021794316175442366892968005183006025)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked122_box : PLift (checkEnumeration [] edges prune (state 122).1 (state 122).2 back input122=some []) := ⟨by decide +kernel⟩
theorem checked122 : checkEnumeration [] edges prune (state 122).1 (state 122).2 back input122=some [] := checked122_box.down
theorem evidence122 : EnumerationEvidence [] edges prune (state 122).1 (state 122).2 back := enumerationEvidence_of_checked checked122
#print axioms checked122
def input123 : List Char := encodedInput [(18,44205457167262970632324377188923876291)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked123_box : PLift (checkEnumeration [] edges prune (state 123).1 (state 123).2 back input123=some []) := ⟨by decide +kernel⟩
theorem checked123 : checkEnumeration [] edges prune (state 123).1 (state 123).2 back input123=some [] := checked123_box.down
theorem evidence123 : EnumerationEvidence [] edges prune (state 123).1 (state 123).2 back := enumerationEvidence_of_checked checked123
#print axioms checked123
def input124 : List Char := encodedInput [(54,319915139653940669975769195218126476392731069788145329323768204544623275774374276978957244323638082330309081965507)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked124_box : PLift (checkEnumeration [] edges prune (state 124).1 (state 124).2 back input124=some []) := ⟨by decide +kernel⟩
theorem checked124 : checkEnumeration [] edges prune (state 124).1 (state 124).2 back input124=some [] := checked124_box.down
theorem evidence124 : EnumerationEvidence [] edges prune (state 124).1 (state 124).2 back := enumerationEvidence_of_checked checked124
#print axioms checked124
def input125 : List Char := encodedInput [(18,44205457109875892253111465777354777539)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked125_box : PLift (checkEnumeration [] edges prune (state 125).1 (state 125).2 back input125=some []) := ⟨by decide +kernel⟩
theorem checked125 : checkEnumeration [] edges prune (state 125).1 (state 125).2 back input125=some [] := checked125_box.down
theorem evidence125 : EnumerationEvidence [] edges prune (state 125).1 (state 125).2 back := enumerationEvidence_of_checked checked125
#print axioms checked125
def input126 : List Char := encodedInput [(18,44205457109871509897015362746596467651)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked126_box : PLift (checkEnumeration [] edges prune (state 126).1 (state 126).2 back input126=some []) := ⟨by decide +kernel⟩
theorem checked126 : checkEnumeration [] edges prune (state 126).1 (state 126).2 back input126=some [] := checked126_box.down
theorem evidence126 : EnumerationEvidence [] edges prune (state 126).1 (state 126).2 back := enumerationEvidence_of_checked checked126
#print axioms checked126
def input127 : List Char := encodedInput [(54,319907150915878239254073191105610351357516727908544123171857644462759932417383171911644009288064880596279265862595)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked127_box : PLift (checkEnumeration [] edges prune (state 127).1 (state 127).2 back input127=some []) := ⟨by decide +kernel⟩
theorem checked127 : checkEnumeration [] edges prune (state 127).1 (state 127).2 back input127=some [] := checked127_box.down
theorem evidence127 : EnumerationEvidence [] edges prune (state 127).1 (state 127).2 back := enumerationEvidence_of_checked checked127
#print axioms checked127
end C3Terminal07G15
