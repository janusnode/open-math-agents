import C3Split07Data
namespace C3Terminal07G16
open CoveredContact C3Split07
open C3Meta07 (edges)
def input128 : List Char := encodedInput [(36,3760584394042649082428763275852750431927877747236727324353505760225052599235)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked128_box : PLift (checkEnumeration [] edges prune (state 128).1 (state 128).2 back input128=some []) := ⟨by decide +kernel⟩
theorem checked128 : checkEnumeration [] edges prune (state 128).1 (state 128).2 back input128=some [] := checked128_box.down
theorem evidence128 : EnumerationEvidence [] edges prune (state 128).1 (state 128).2 back := enumerationEvidence_of_checked checked128
#print axioms checked128
def input129 : List Char := encodedInput [(36,3760584394042276272802495190108824696722454597512937790902852049256504370115)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked129_box : PLift (checkEnumeration [] edges prune (state 129).1 (state 129).2 back input129=some []) := ⟨by decide +kernel⟩
theorem checked129 : checkEnumeration [] edges prune (state 129).1 (state 129).2 back input129=some [] := checked129_box.down
theorem evidence129 : EnumerationEvidence [] edges prune (state 129).1 (state 129).2 back := enumerationEvidence_of_checked checked129
#print axioms checked129
def input130 : List Char := encodedInput [(18,49563416857951894914006825416021255107)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked130_box : PLift (checkEnumeration [] edges prune (state 130).1 (state 130).2 back input130=some []) := ⟨by decide +kernel⟩
theorem checked130 : checkEnumeration [] edges prune (state 130).1 (state 130).2 back input130=some [] := checked130_box.down
theorem evidence130 : EnumerationEvidence [] edges prune (state 130).1 (state 130).2 back := enumerationEvidence_of_checked checked130
#print axioms checked130
def input131 : List Char := encodedInput [(36,3760585019003375142282474177714526782521310608762874735665192930302921286595)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked131_box : PLift (checkEnumeration [] edges prune (state 131).1 (state 131).2 back input131=some []) := ⟨by decide +kernel⟩
theorem checked131 : checkEnumeration [] edges prune (state 131).1 (state 131).2 back input131=some [] := checked131_box.down
theorem evidence131 : EnumerationEvidence [] edges prune (state 131).1 (state 131).2 back := enumerationEvidence_of_checked checked131
#print axioms checked131
def input132 : List Char := encodedInput [(18,44205464456253921944643435794967307203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked132_box : PLift (checkEnumeration [] edges prune (state 132).1 (state 132).2 back input132=some []) := ⟨by decide +kernel⟩
theorem checked132 : checkEnumeration [] edges prune (state 132).1 (state 132).2 back input132=some [] := checked132_box.down
theorem evidence132 : EnumerationEvidence [] edges prune (state 132).1 (state 132).2 back := enumerationEvidence_of_checked checked132
#print axioms checked132
def input133 : List Char := encodedInput [(18,44205457109875585624641938280682365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked133_box : PLift (checkEnumeration [] edges prune (state 133).1 (state 133).2 back input133=some []) := ⟨by decide +kernel⟩
theorem checked133 : checkEnumeration [] edges prune (state 133).1 (state 133).2 back input133=some [] := checked133_box.down
theorem evidence133 : EnumerationEvidence [] edges prune (state 133).1 (state 133).2 back := enumerationEvidence_of_checked checked133
#print axioms checked133
def input134 : List Char := encodedInput [(36,3760584394042276272802495190108824696722454597512937790902852049256504370115)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked134_box : PLift (checkEnumeration [] edges prune (state 134).1 (state 134).2 back input134=some []) := ⟨by decide +kernel⟩
theorem checked134 : checkEnumeration [] edges prune (state 134).1 (state 134).2 back input134=some [] := checked134_box.down
theorem evidence134 : EnumerationEvidence [] edges prune (state 134).1 (state 134).2 back := enumerationEvidence_of_checked checked134
#print axioms checked134
def input135 : List Char := encodedInput [(36,4216389200245190582929484766650864567770067128882938604600619233182304986051)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked135_box : PLift (checkEnumeration [] edges prune (state 135).1 (state 135).2 back input135=some []) := ⟨by decide +kernel⟩
theorem checked135 : checkEnumeration [] edges prune (state 135).1 (state 135).2 back input135=some [] := checked135_box.down
theorem evidence135 : EnumerationEvidence [] edges prune (state 135).1 (state 135).2 back := enumerationEvidence_of_checked checked135
#print axioms checked135
end C3Terminal07G16
