import C3Prefix09First
import C3Prefix09Later00
import C3Prefix09Later01
import C3Prefix09Later02
import C3Prefix09Later03
import C3Prefix09Later04
import C3Prefix09Later05
import C3Prefix09Later06
import C3Prefix09Later07
import C3Prefix09Later08
import C3Prefix09Later09
import C3Prefix09Later10
import C3Prefix09Later11
namespace C3PrefixFallback09
open CoveredContact C3Split09 C3Meta09
theorem full_frontier_checked :
    enumerateStates prune S (rootContact portP center portQ) front=frontier := by
  have hfull : (fun i : Fin 12 =>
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
    · exact later11_checked
  rw [←front_split,enumerateStates_append _ _ _ C3Split09.root_prune,early_checked]
  change ((List.finRange 12).map earlyState).flatMap _=frontier
  rw [List.flatMap_map]
  change (List.finRange 12).flatMap (fun i =>
    enumerateStates prune (earlyState i).1 (earlyState i).2 second)=frontier
  rw [hfull]
  exact later_flatten
#print axioms full_frontier_checked
end C3PrefixFallback09
namespace C3Split09
open CoveredContact C3Meta09
theorem frontier_checked :
    enumerateStates prune S (rootContact portP center portQ) front=frontier :=
  C3PrefixFallback09.full_frontier_checked
#print axioms frontier_checked
end C3Split09
