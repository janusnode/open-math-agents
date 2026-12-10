import C3Split07Data
namespace C3Terminal07G02
open CoveredContact C3Split07
open C3Meta07 (edges)
def input016 : List Char := encodedInput [(54,319907150915878239258159485274137330446571229959425345935783169808398834960936586424763340006159630352131969262531)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked016_box : PLift (checkEnumeration [] edges prune (state 16).1 (state 16).2 back input016=some []) := ⟨by decide +kernel⟩
theorem checked016 : checkEnumeration [] edges prune (state 16).1 (state 16).2 back input016=some [] := checked016_box.down
theorem evidence016 : EnumerationEvidence [] edges prune (state 16).1 (state 16).2 back := enumerationEvidence_of_checked checked016
#print axioms checked016
def input017 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked017_box : PLift (checkEnumeration [] edges prune (state 17).1 (state 17).2 back input017=some []) := ⟨by decide +kernel⟩
theorem checked017 : checkEnumeration [] edges prune (state 17).1 (state 17).2 back input017=some [] := checked017_box.down
theorem evidence017 : EnumerationEvidence [] edges prune (state 17).1 (state 17).2 back := enumerationEvidence_of_checked checked017
#print axioms checked017
def input018 : List Char := encodedInput [(18,49563416857152678336148893576609932227)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked018_box : PLift (checkEnumeration [] edges prune (state 18).1 (state 18).2 back input018=some []) := ⟨by decide +kernel⟩
theorem checked018 : checkEnumeration [] edges prune (state 18).1 (state 18).2 back input018=some [] := checked018_box.down
theorem evidence018 : EnumerationEvidence [] edges prune (state 18).1 (state 18).2 back := enumerationEvidence_of_checked checked018
#print axioms checked018
def input019 : List Char := encodedInput [(18,44204353236632969776282712522068075459)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked019_box : PLift (checkEnumeration [] edges prune (state 19).1 (state 19).2 back input019=some []) := ⟨by decide +kernel⟩
theorem checked019 : checkEnumeration [] edges prune (state 19).1 (state 19).2 back input019=some [] := checked019_box.down
theorem evidence019 : EnumerationEvidence [] edges prune (state 19).1 (state 19).2 back := enumerationEvidence_of_checked checked019
#print axioms checked019
def input020 : List Char := encodedInput [(54,319915139653940638154549838881023604440527310285320317147923892605193350344142891135761457320563500425897958974403)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked020_box : PLift (checkEnumeration [] edges prune (state 20).1 (state 20).2 back input020=some []) := ⟨by decide +kernel⟩
theorem checked020 : checkEnumeration [] edges prune (state 20).1 (state 20).2 back input020=some [] := checked020_box.down
theorem evidence020 : EnumerationEvidence [] edges prune (state 20).1 (state 20).2 back := enumerationEvidence_of_checked checked020
#print axioms checked020
def input021 : List Char := encodedInput [(54,319915139653940569802964689411900967799832712859652521306335636473082668681844053531721682393190348054482037515203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked021_box : PLift (checkEnumeration [] edges prune (state 21).1 (state 21).2 back input021=some []) := ⟨by decide +kernel⟩
theorem checked021 : checkEnumeration [] edges prune (state 21).1 (state 21).2 back input021=some [] := checked021_box.down
theorem evidence021 : EnumerationEvidence [] edges prune (state 21).1 (state 21).2 back := enumerationEvidence_of_checked checked021
#print axioms checked021
def input022 : List Char := encodedInput [(18,44995504560759486543286756406972965827)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked022_box : PLift (checkEnumeration [] edges prune (state 22).1 (state 22).2 back input022=some []) := ⟨by decide +kernel⟩
theorem checked022 : checkEnumeration [] edges prune (state 22).1 (state 22).2 back input022=some [] := checked022_box.down
theorem evidence022 : EnumerationEvidence [] edges prune (state 22).1 (state 22).2 back := enumerationEvidence_of_checked checked022
#print axioms checked022
def input023 : List Char := encodedInput [(36,3760490486892678494304247352650605490718919647910663689050175475559940498371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked023_box : PLift (checkEnumeration [] edges prune (state 23).1 (state 23).2 back input023=some []) := ⟨by decide +kernel⟩
theorem checked023 : checkEnumeration [] edges prune (state 23).1 (state 23).2 back input023=some [] := checked023_box.down
theorem evidence023 : EnumerationEvidence [] edges prune (state 23).1 (state 23).2 back := enumerationEvidence_of_checked checked023
#print axioms checked023
end C3Terminal07G02
