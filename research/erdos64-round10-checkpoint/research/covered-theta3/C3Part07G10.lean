import C3Split07
namespace C3Part07G10
open CoveredContact C3Split07
open C3Meta07 (edges)
def input080 : List Char := encodedInput [(18,44205464456253921944643435794967307203)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked080 : checkEnumeration targets edges prune (state 80).1 (state 80).2 back input080=some [] := by decide
theorem evidence080 : EnumerationEvidence targets edges prune (state 80).1 (state 80).2 back := enumerationEvidence_of_checked checked080
#print axioms checked080
def input081 : List Char := encodedInput [(36,3760490486892678494175517727217870826611460537882760625182172223069378847683)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked081 : checkEnumeration targets edges prune (state 81).1 (state 81).2 back input081=some [] := by decide
theorem evidence081 : EnumerationEvidence targets edges prune (state 81).1 (state 81).2 back := enumerationEvidence_of_checked checked081
#print axioms checked081
def input082 : List Char := encodedInput [(18,44205457109875585624641938280682365891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked082 : checkEnumeration targets edges prune (state 82).1 (state 82).2 back input082=some [] := by decide
theorem evidence082 : EnumerationEvidence targets edges prune (state 82).1 (state 82).2 back := enumerationEvidence_of_checked checked082
#print axioms checked082
def input083 : List Char := encodedInput [(36,3760584394042276304972641583965563611380875391452228173805581955645727056835)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked083 : checkEnumeration targets edges prune (state 83).1 (state 83).2 back input083=some [] := by decide
theorem evidence083 : EnumerationEvidence targets edges prune (state 83).1 (state 83).2 back := enumerationEvidence_of_checked checked083
#print axioms checked083
def input084 : List Char := encodedInput [(18,51583507168559399027586066107431936963)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked084 : checkEnumeration targets edges prune (state 84).1 (state 84).2 back input084=some [] := by decide
theorem evidence084 : EnumerationEvidence targets edges prune (state 84).1 (state 84).2 back := enumerationEvidence_of_checked checked084
#print axioms checked084
def input085 : List Char := encodedInput [(54,319907150915878239235735793246647307608928179821415461693266259042403474773673677073711062894585818563765051597763)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked085 : checkEnumeration targets edges prune (state 85).1 (state 85).2 back input085=some [] := by decide
theorem evidence085 : EnumerationEvidence targets edges prune (state 85).1 (state 85).2 back := enumerationEvidence_of_checked checked085
#print axioms checked085
def input086 : List Char := encodedInput [(18,51583507168559426143887304503591723971)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked086 : checkEnumeration targets edges prune (state 86).1 (state 86).2 back input086=some [] := by decide
theorem evidence086 : EnumerationEvidence targets edges prune (state 86).1 (state 86).2 back := enumerationEvidence_of_checked checked086
#print axioms checked086
def input087 : List Char := encodedInput [(18,44885048397149549703200880790514492355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked087 : checkEnumeration targets edges prune (state 87).1 (state 87).2 back input087=some [] := by decide
theorem evidence087 : EnumerationEvidence targets edges prune (state 87).1 (state 87).2 back := enumerationEvidence_of_checked checked087
#print axioms checked087
end C3Part07G10
