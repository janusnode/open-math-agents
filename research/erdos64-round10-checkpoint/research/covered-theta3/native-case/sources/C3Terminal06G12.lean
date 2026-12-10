import C3Split06Data
namespace C3Terminal06G12
open CoveredContact C3Split06
open C3Meta06 (edges)
def input066 : List Char := encodedInput [(36,3760585073347808652372624925924539005660368386961525179977285387235621610435)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked066_box : PLift (checkEnumeration [] edges prune (state 66).1 (state 66).2 back input066=some []) := ⟨by decide +kernel⟩
theorem checked066 : checkEnumeration [] edges prune (state 66).1 (state 66).2 back input066=some [] := checked066_box.down
theorem evidence066 : EnumerationEvidence [] edges prune (state 66).1 (state 66).2 back := enumerationEvidence_of_checked checked066
#print axioms checked066
def input067 : List Char := encodedInput [(36,3760584394057303175133395310767074457079631584856584545306903731766022644675)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked067_box : PLift (checkEnumeration [] edges prune (state 67).1 (state 67).2 back input067=some []) := ⟨by decide +kernel⟩
theorem checked067 : checkEnumeration [] edges prune (state 67).1 (state 67).2 back input067=some [] := checked067_box.down
theorem evidence067 : EnumerationEvidence [] edges prune (state 67).1 (state 67).2 back := enumerationEvidence_of_checked checked067
#print axioms checked067
def input068 : List Char := encodedInput [(36,4216389200210259056239583486717903631424665205298362289743277585308171641795)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked068_box : PLift (checkEnumeration [] edges prune (state 68).1 (state 68).2 back input068=some []) := ⟨by decide +kernel⟩
theorem checked068 : checkEnumeration [] edges prune (state 68).1 (state 68).2 back input068=some [] := checked068_box.down
theorem evidence068 : EnumerationEvidence [] edges prune (state 68).1 (state 68).2 back := enumerationEvidence_of_checked checked068
#print axioms checked068
end C3Terminal06G12
