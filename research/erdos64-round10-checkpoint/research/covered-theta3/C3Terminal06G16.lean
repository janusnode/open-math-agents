import C3Split06Data
namespace C3Terminal06G16
open CoveredContact C3Split06
open C3Meta06 (edges)
def input086 : List Char := encodedInput [(18,51583507168559428523662531100106580931)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked086_box : PLift (checkEnumeration [] edges prune (state 86).1 (state 86).2 back input086=some []) := ⟨by decide +kernel⟩
theorem checked086 : checkEnumeration [] edges prune (state 86).1 (state 86).2 back input086=some [] := checked086_box.down
theorem evidence086 : EnumerationEvidence [] edges prune (state 86).1 (state 86).2 back := enumerationEvidence_of_checked checked086
#print axioms checked086
def input087 : List Char := encodedInput [(36,3760584394057303175134401010965767696643608841951873369110275544431710757827)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked087_box : PLift (checkEnumeration [] edges prune (state 87).1 (state 87).2 back input087=some []) := ⟨by decide +kernel⟩
theorem checked087 : checkEnumeration [] edges prune (state 87).1 (state 87).2 back input087=some [] := checked087_box.down
theorem evidence087 : EnumerationEvidence [] edges prune (state 87).1 (state 87).2 back := enumerationEvidence_of_checked checked087
#print axioms checked087
def input088 : List Char := encodedInput [(64,566631625785405774901467274584580160609071623735519646152923509852241307829929744409658862616261020236776224590966887900634704950076355),(8,37443478620647650)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked088_box : PLift (checkEnumeration [] edges prune (state 88).1 (state 88).2 back input088=some []) := ⟨by decide +kernel⟩
theorem checked088 : checkEnumeration [] edges prune (state 88).1 (state 88).2 back input088=some [] := checked088_box.down
theorem evidence088 : EnumerationEvidence [] edges prune (state 88).1 (state 88).2 back := enumerationEvidence_of_checked checked088
#print axioms checked088
def input089 : List Char := encodedInput [(54,319915139653940569937506841576841104825691013687715130289911811868477807908430933605344303177340352825779550954435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked089_box : PLift (checkEnumeration [] edges prune (state 89).1 (state 89).2 back input089=some []) := ⟨by decide +kernel⟩
theorem checked089 : checkEnumeration [] edges prune (state 89).1 (state 89).2 back input089=some [] := checked089_box.down
theorem evidence089 : EnumerationEvidence [] edges prune (state 89).1 (state 89).2 back := enumerationEvidence_of_checked checked089
#print axioms checked089
def input090 : List Char := encodedInput [(18,49563416857159444039249435992001356739)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked090_box : PLift (checkEnumeration [] edges prune (state 90).1 (state 90).2 back input090=some []) := ⟨by decide +kernel⟩
theorem checked090 : checkEnumeration [] edges prune (state 90).1 (state 90).2 back input090=some [] := checked090_box.down
theorem evidence090 : EnumerationEvidence [] edges prune (state 90).1 (state 90).2 back := enumerationEvidence_of_checked checked090
#print axioms checked090
end C3Terminal06G16
