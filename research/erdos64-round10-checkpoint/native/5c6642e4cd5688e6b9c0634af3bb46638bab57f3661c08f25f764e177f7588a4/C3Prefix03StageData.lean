import C3Split03Data
import CoveredEnumerationSplit
namespace C3PrefixFallback03
open CoveredContact C3Split03 C3Meta03
def first := front.take 3
def second := front.drop 3
def earlySupport : Finset (Fin 36) := {0,1,2,3,4,5,6,7,8,9,10,11,17,18,19,20,21,22,23,24,25,26,27,28,29}
def earlyContacts : Fin 12 → Fin 12 → Option (Fin 36) := ![![some 9,some 10,some 29,none,none,none,none,none,none,none,none,none],![some 9,some 10,some 29,some 28,none,none,none,none,none,none,none,none],![some 9,some 10,some 29,some 28,some 27,none,none,none,none,none,none,none],![some 9,some 10,some 29,some 28,some 27,some 26,some 25,some 24,none,none,none,none],![some 9,some 10,some 29,none,none,none,none,none,none,none,none,some 8],![some 9,some 10,some 29,some 28,none,none,none,none,none,none,none,some 8],![some 9,some 10,some 29,some 28,some 27,none,none,none,none,none,none,some 8],![some 9,some 10,some 29,some 28,some 27,some 26,some 25,some 24,none,none,none,some 8],![some 9,some 10,some 29,none,none,none,none,none,none,none,some 7,some 8],![some 9,some 10,some 29,some 28,none,none,none,none,none,none,some 7,some 8],![some 9,some 10,some 29,some 28,some 27,none,none,none,none,none,some 7,some 8],![some 9,some 10,some 29,some 28,some 27,some 26,some 25,some 24,none,none,some 7,some 8]]
def earlyState (i : Fin 12) : PartialState (Fin 36) := (earlySupport,earlyContacts i)
def earlyFrontier : List (PartialState (Fin 36)) := (List.finRange 12).map earlyState
def later0 : List (PartialState (Fin 36)) := [state 0,state 1,state 2,state 3,state 4,state 5,state 6,state 7,state 8,state 9,state 10,state 11,state 12,state 13,state 14,state 15,state 16,state 17,state 18]
def later1 : List (PartialState (Fin 36)) := [state 19,state 20,state 21,state 22,state 23,state 24,state 25,state 26,state 27,state 28,state 29,state 30,state 31,state 32,state 33,state 34,state 35,state 36,state 37]
def later2 : List (PartialState (Fin 36)) := [state 38,state 39,state 40,state 41,state 42,state 43,state 44,state 45,state 46,state 47,state 48,state 49,state 50,state 51,state 52,state 53,state 54,state 55,state 56]
def later3 : List (PartialState (Fin 36)) := [state 57]
def later4 : List (PartialState (Fin 36)) := [state 58,state 59,state 60,state 61,state 62]
def later5 : List (PartialState (Fin 36)) := [state 63,state 64,state 65,state 66,state 67]
def later6 : List (PartialState (Fin 36)) := [state 68,state 69,state 70,state 71,state 72]
def later7 : List (PartialState (Fin 36)) := [state 73]
def later8 : List (PartialState (Fin 36)) := [state 74]
def later9 : List (PartialState (Fin 36)) := [state 75]
def later10 : List (PartialState (Fin 36)) := [state 76]
def later11 : List (PartialState (Fin 36)) := [state 77]
def later : Fin 12 → List (PartialState (Fin 36)) := ![later0,later1,later2,later3,later4,later5,later6,later7,later8,later9,later10,later11]
theorem front_split : first++second=front := List.take_append_drop _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def later_flatten_box : PLift ((List.finRange 12).flatMap later=frontier) := ⟨by decide +kernel⟩
theorem later_flatten : (List.finRange 12).flatMap later=frontier := later_flatten_box.down
end C3PrefixFallback03
