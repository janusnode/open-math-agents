import C3Split06
namespace C3Part06G03
open CoveredContact C3Split06
open C3Meta06 (edges)
def input017 : List Char := encodedInput [(18,49563416857152680715778879085142090691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked017 : checkEnumeration targets edges prune (state 17).1 (state 17).2 back input017=some [] := by decide
theorem evidence017 : EnumerationEvidence targets edges prune (state 17).1 (state 17).2 back := enumerationEvidence_of_checked checked017
#print axioms checked017
def input018 : List Char := encodedInput [(36,3760584394057303175134401010965767696648287209778051200008738841977986753475)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked018 : checkEnumeration targets edges prune (state 18).1 (state 18).2 back input018=some [] := by decide
theorem evidence018 : EnumerationEvidence targets edges prune (state 18).1 (state 18).2 back := enumerationEvidence_of_checked checked018
#print axioms checked018
def input019 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked019 : checkEnumeration targets edges prune (state 19).1 (state 19).2 back input019=some [] := by decide
theorem evidence019 : EnumerationEvidence targets edges prune (state 19).1 (state 19).2 back := enumerationEvidence_of_checked checked019
#print axioms checked019
def input020 : List Char := encodedInput [(64,566631625785405774901467274584580160609071623735519646152923509852241307829929744409658862616261020236776224590966887900634704950076355),(8,37443478620647650)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked020 : checkEnumeration targets edges prune (state 20).1 (state 20).2 back input020=some [] := by decide
theorem evidence020 : EnumerationEvidence targets edges prune (state 20).1 (state 20).2 back := enumerationEvidence_of_checked checked020
#print axioms checked020
def input021 : List Char := encodedInput [(54,319915139653940569937506841576841104825691013687715130289911811868477807908430933605344303177340352825779550954435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked021 : checkEnumeration targets edges prune (state 21).1 (state 21).2 back input021=some [] := by decide
theorem evidence021 : EnumerationEvidence targets edges prune (state 21).1 (state 21).2 back := enumerationEvidence_of_checked checked021
#print axioms checked021
def input022 : List Char := encodedInput [(18,44995586329213949278907245834810483651)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked022 : checkEnumeration targets edges prune (state 22).1 (state 22).2 back input022=some [] := by decide
theorem evidence022 : EnumerationEvidence targets edges prune (state 22).1 (state 22).2 back := enumerationEvidence_of_checked checked022
#print axioms checked022
def input023 : List Char := encodedInput [(36,3760491736738956016740939083541758040519610408557655905128211083157444502467)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked023 : checkEnumeration targets edges prune (state 23).1 (state 23).2 back input023=some [] := by decide
theorem evidence023 : EnumerationEvidence targets edges prune (state 23).1 (state 23).2 back := enumerationEvidence_of_checked checked023
#print axioms checked023
def input024 : List Char := encodedInput [(18,44204367928505356015175815024874365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked024 : checkEnumeration targets edges prune (state 24).1 (state 24).2 back input024=some [] := by decide
theorem evidence024 : EnumerationEvidence targets edges prune (state 24).1 (state 24).2 back := enumerationEvidence_of_checked checked024
#print axioms checked024
end C3Part06G03
