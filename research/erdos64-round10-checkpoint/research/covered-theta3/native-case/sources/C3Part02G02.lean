import C3Split02Data
namespace C3Part02G02
open CoveredContact C3Split02
open C3Meta02 (edges)
def input016 : List Char := encodedInput [(18,44205462225429886989414072216873345987)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked016_box : PLift (checkEnumeration targets edges prune (state 16).1 (state 16).2 back input016=some []) := ⟨by decide +kernel⟩
theorem checked016 : checkEnumeration targets edges prune (state 16).1 (state 16).2 back input016=some [] := checked016_box.down
theorem evidence016 : EnumerationEvidence targets edges prune (state 16).1 (state 16).2 back := enumerationEvidence_of_checked checked016
#print axioms checked016
def input017 : List Char := encodedInput [(36,4216389200210259056239244886018566807836575775596318623915418649652934484931)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked017_box : PLift (checkEnumeration targets edges prune (state 17).1 (state 17).2 back input017=some []) := ⟨by decide +kernel⟩
theorem checked017 : checkEnumeration targets edges prune (state 17).1 (state 17).2 back input017=some [] := checked017_box.down
theorem evidence017 : EnumerationEvidence targets edges prune (state 17).1 (state 17).2 back := enumerationEvidence_of_checked checked017
#print axioms checked017
def input018 : List Char := encodedInput [(18,44205462225429924768345935174035055555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked018_box : PLift (checkEnumeration targets edges prune (state 18).1 (state 18).2 back input018=some []) := ⟨by decide +kernel⟩
theorem checked018 : checkEnumeration targets edges prune (state 18).1 (state 18).2 back input018=some [] := checked018_box.down
theorem evidence018 : EnumerationEvidence targets edges prune (state 18).1 (state 18).2 back := enumerationEvidence_of_checked checked018
#print axioms checked018
def input019 : List Char := encodedInput [(64,509314356871195758268738782682563784150516801210976995359408932106123003201449588060296824687610406272359905262577531704178895508745155),(64,280397149734945413107581864114612501394525846333226943638546663402339236987756235827085954779256336470959535129244682235236077146534501),(64,572359019866861359842846153287449770145942883618163489348211073227877120561251177365033210471070646877631358330773886793416365816670029),(64,291835054050684058121922684145266425806695832771852278884310528888719619571671760186178786753240479045270938263142159702549283185125971),(30,855057896357427809757628899832586945304580310260034995223932099)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked019_box : PLift (checkEnumeration targets edges prune (state 19).1 (state 19).2 back input019=some []) := ⟨by decide +kernel⟩
theorem checked019 : checkEnumeration targets edges prune (state 19).1 (state 19).2 back input019=some [] := checked019_box.down
theorem evidence019 : EnumerationEvidence targets edges prune (state 19).1 (state 19).2 back := enumerationEvidence_of_checked checked019
#print axioms checked019
def input020 : List Char := encodedInput [(18,44204369525545481989936648239136383939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked020_box : PLift (checkEnumeration targets edges prune (state 20).1 (state 20).2 back input020=some []) := ⟨by decide +kernel⟩
theorem checked020 : checkEnumeration targets edges prune (state 20).1 (state 20).2 back input020=some [] := checked020_box.down
theorem evidence020 : EnumerationEvidence targets edges prune (state 20).1 (state 20).2 back := enumerationEvidence_of_checked checked020
#print axioms checked020
def input021 : List Char := encodedInput [(18,44204369525545444211004785281974674371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked021_box : PLift (checkEnumeration targets edges prune (state 21).1 (state 21).2 back input021=some []) := ⟨by decide +kernel⟩
theorem checked021 : checkEnumeration targets edges prune (state 21).1 (state 21).2 back input021=some [] := checked021_box.down
theorem evidence021 : EnumerationEvidence targets edges prune (state 21).1 (state 21).2 back := enumerationEvidence_of_checked checked021
#print axioms checked021
def input022 : List Char := encodedInput [(64,594491410871931722610549955891422817548201547429147533503691314662863149251236330971810282986423104485137243878881745928927427756303299),(8,41981847056507495)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked022_box : PLift (checkEnumeration targets edges prune (state 22).1 (state 22).2 back input022=some []) := ⟨by decide +kernel⟩
theorem checked022 : checkEnumeration targets edges prune (state 22).1 (state 22).2 back input022=some [] := checked022_box.down
theorem evidence022 : EnumerationEvidence targets edges prune (state 22).1 (state 22).2 back := enumerationEvidence_of_checked checked022
#print axioms checked022
def input023 : List Char := encodedInput [(54,358690724226892542377592238664926804081385245075926389139805256843412595446145878884175963565386972128901591737283)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked023_box : PLift (checkEnumeration targets edges prune (state 23).1 (state 23).2 back input023=some []) := ⟨by decide +kernel⟩
theorem checked023 : checkEnumeration targets edges prune (state 23).1 (state 23).2 back input023=some [] := checked023_box.down
theorem evidence023 : EnumerationEvidence targets edges prune (state 23).1 (state 23).2 back := enumerationEvidence_of_checked checked023
#print axioms checked023
end C3Part02G02
