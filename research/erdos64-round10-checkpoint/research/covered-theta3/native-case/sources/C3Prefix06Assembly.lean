import C3Prefix06First
import C3Prefix06Later00
import C3Prefix06Later01
import C3Prefix06Later02
import C3Prefix06Later03
import C3Prefix06Later04
import C3Prefix06Later05
import C3Prefix06Later06
import C3Prefix06Later07
import C3Prefix06Later08
import C3Prefix06Later09
import C3Prefix06Later10
namespace C3PrefixFallback06
open CoveredContact C3Split06 C3Meta06
theorem full_frontier_checked :
    enumerateStates prune S (rootContact portP center portQ) front=frontier := by
  have hfull : (fun i : Fin 11 =>
      enumerateStates prune (earlyState i).1 (earlyState i).2 second)=later := by
    funext i
    fin_cases i
    · exact later00_checked
    · exact later01_checked
    · exact later02_checked
    · exact later03_checked
    · exact later04_checked
    · exact later05_checked
    · exact later06_checked
    · exact later07_checked
    · exact later08_checked
    · exact later09_checked
    · exact later10_checked
  rw [←front_split,enumerateStates_append _ _ _ C3Split06.root_prune,early_checked]
  change ((List.finRange 11).map earlyState).flatMap _=frontier
  rw [List.flatMap_map]
  change (List.finRange 11).flatMap (fun i =>
    enumerateStates prune (earlyState i).1 (earlyState i).2 second)=frontier
  rw [hfull]
  exact later_flatten
#print axioms full_frontier_checked
end C3PrefixFallback06
namespace C3Split06
open CoveredContact C3Meta06
theorem frontier_checked :
    enumerateStates prune S (rootContact portP center portQ) front=frontier :=
  C3PrefixFallback06.full_frontier_checked
#print axioms frontier_checked
end C3Split06
