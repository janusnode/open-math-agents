import C3Split07Data
import CoveredEnumerationSplit
namespace C3PrefixFallback07
open CoveredContact C3Split07 C3Meta07
def first := front.take 4
def second := front.drop 4
def earlySupport : Finset (Fin 40) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,34}
def earlyContacts : Fin 11 → Fin 12 → Option (Fin 40) := ![![some 13,some 12,some 34,none,none,none,none,none,none,none,none,none],![some 13,some 12,some 34,none,none,none,some 9,some 10,none,none,none,none],![some 13,some 12,some 34,none,none,none,some 9,some 8,none,none,none,none],![some 13,some 12,some 34,none,none,none,none,some 8,some 9,none,none,none],![some 13,some 12,some 34,none,none,none,none,some 10,some 9,none,none,none],![some 13,some 12,some 34,none,none,none,none,none,none,none,none,some 14],![some 13,some 12,some 34,none,none,none,some 9,some 10,none,none,none,some 14],![some 13,some 12,some 34,none,none,none,some 9,some 8,none,none,none,some 14],![some 13,some 12,some 34,none,none,none,none,some 8,some 9,none,none,some 14],![some 13,some 12,some 34,none,none,none,none,some 10,some 9,none,none,some 14],![some 13,some 12,some 34,none,none,none,none,none,none,none,some 15,some 14]]
def earlyState (i : Fin 11) : PartialState (Fin 40) := (earlySupport,earlyContacts i)
def earlyFrontier : List (PartialState (Fin 40)) := (List.finRange 11).map earlyState
def later0 : List (PartialState (Fin 40)) := [state 0,state 1,state 2,state 3,state 4,state 5,state 6,state 7,state 8,state 9,state 10,state 11,state 12,state 13,state 14,state 15,state 16,state 17,state 18,state 19,state 20,state 21,state 22,state 23,state 24,state 25,state 26,state 27,state 28,state 29,state 30,state 31,state 32,state 33,state 34,state 35,state 36,state 37,state 38,state 39,state 40,state 41,state 42,state 43,state 44,state 45,state 46,state 47,state 48,state 49,state 50]
def later1 : List (PartialState (Fin 40)) := [state 51,state 52,state 53,state 54,state 55,state 56,state 57,state 58,state 59]
def later2 : List (PartialState (Fin 40)) := [state 60,state 61,state 62]
def later3 : List (PartialState (Fin 40)) := [state 63,state 64,state 65]
def later4 : List (PartialState (Fin 40)) := [state 66,state 67,state 68]
def later5 : List (PartialState (Fin 40)) := [state 69,state 70,state 71,state 72,state 73,state 74,state 75,state 76,state 77,state 78,state 79,state 80,state 81,state 82,state 83,state 84,state 85,state 86,state 87,state 88,state 89,state 90,state 91,state 92,state 93,state 94,state 95,state 96,state 97,state 98,state 99,state 100,state 101,state 102,state 103,state 104,state 105,state 106]
def later6 : List (PartialState (Fin 40)) := [state 107,state 108,state 109,state 110,state 111,state 112]
def later7 : List (PartialState (Fin 40)) := [state 113,state 114,state 115]
def later8 : List (PartialState (Fin 40)) := [state 116,state 117,state 118]
def later9 : List (PartialState (Fin 40)) := [state 119,state 120,state 121]
def later10 : List (PartialState (Fin 40)) := [state 122,state 123,state 124,state 125,state 126,state 127,state 128,state 129,state 130,state 131,state 132,state 133,state 134,state 135,state 136,state 137,state 138,state 139,state 140,state 141,state 142,state 143,state 144,state 145,state 146,state 147,state 148,state 149,state 150]
def later : Fin 11 → List (PartialState (Fin 40)) := ![later0,later1,later2,later3,later4,later5,later6,later7,later8,later9,later10]
theorem front_split : first++second=front := List.take_append_drop _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def later_flatten_box : PLift ((List.finRange 11).flatMap later=frontier) := ⟨by decide +kernel⟩
theorem later_flatten : (List.finRange 11).flatMap later=frontier := later_flatten_box.down
end C3PrefixFallback07
