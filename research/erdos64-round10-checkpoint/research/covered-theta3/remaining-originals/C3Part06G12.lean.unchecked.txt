import C3Split06
namespace C3Part06G12
open CoveredContact C3Split06
open C3Meta06 (edges)
def input066 : List Char := encodedInput [(36,3760585073347808652372624925924539005660368386961525179977285387235621610435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked066 : checkEnumeration targets edges prune (state 66).1 (state 66).2 back input066=some [] := by decide
theorem evidence066 : EnumerationEvidence targets edges prune (state 66).1 (state 66).2 back := enumerationEvidence_of_checked checked066
#print axioms checked066
def input067 : List Char := encodedInput [(36,3760584394057303175133395310767074457079631584856584545306903731766022644675)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked067 : checkEnumeration targets edges prune (state 67).1 (state 67).2 back input067=some [] := by decide
theorem evidence067 : EnumerationEvidence targets edges prune (state 67).1 (state 67).2 back := enumerationEvidence_of_checked checked067
#print axioms checked067
def input068 : List Char := encodedInput [(36,4216389200210259056239583486717903631424665205298362289743277585308171641795)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked068 : checkEnumeration targets edges prune (state 68).1 (state 68).2 back input068=some [] := by decide
theorem evidence068 : EnumerationEvidence targets edges prune (state 68).1 (state 68).2 back := enumerationEvidence_of_checked checked068
#print axioms checked068
end C3Part06G12
