import C3Split05Data
import CoveredEnumerationSplit
namespace C3PrefixFallback05
open CoveredContact C3Split05 C3Meta05
def first := front.take 2
def second := front.drop 2
def earlySupport : Finset (Fin 43) := {0,1,2,3,4,5,6,7,8,9,10,11,17,18,19,20,21,37}
def earlyContacts : Fin 3 → Fin 12 → Option (Fin 43) := ![![some 3,some 2,some 37,none,none,none,none,none,none,none,none,none],![some 3,some 2,some 37,none,none,none,none,none,none,none,none,some 4],![some 3,some 2,some 37,none,none,none,none,none,none,none,some 5,some 4]]
def earlyState (i : Fin 3) : PartialState (Fin 43) := (earlySupport,earlyContacts i)
def earlyFrontier : List (PartialState (Fin 43)) := (List.finRange 3).map earlyState
def later0 : List (PartialState (Fin 43)) := [state 0,state 1,state 2,state 3,state 4,state 5,state 6,state 7]
def later1 : List (PartialState (Fin 43)) := [state 8,state 9,state 10,state 11]
def later2 : List (PartialState (Fin 43)) := [state 12,state 13,state 14,state 15]
def later : Fin 3 → List (PartialState (Fin 43)) := ![later0,later1,later2]
theorem front_split : first++second=front := List.take_append_drop _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem later_flatten : (List.finRange 3).flatMap later=frontier := by decide
end C3PrefixFallback05
