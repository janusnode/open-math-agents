import C3Prefix05First
import C3Prefix05Later00
import C3Prefix05Later01
import C3Prefix05Later02
namespace C3PrefixFallback05
open CoveredContact C3Split05 C3Meta05
theorem full_frontier_checked :
    enumerateStates prune S (rootContact portP center portQ) front=frontier := by
  have hfull : (fun i : Fin 3 =>
      enumerateStates prune (earlyState i).1 (earlyState i).2 second)=later := by
    funext i
    fin_cases i
    · exact later00_checked
    · exact later01_checked
    · exact later02_checked
  rw [←front_split,enumerateStates_append _ _ _ C3Split05.root_prune,early_checked]
  change ((List.finRange 3).map earlyState).flatMap _=frontier
  rw [List.flatMap_map]
  change (List.finRange 3).flatMap (fun i =>
    enumerateStates prune (earlyState i).1 (earlyState i).2 second)=frontier
  rw [hfull]
  exact later_flatten

#print axioms full_frontier_checked
end C3PrefixFallback05

namespace C3Split05
open CoveredContact C3Meta05
theorem frontier_checked :
    enumerateStates prune S (rootContact portP center portQ) front=frontier :=
  C3PrefixFallback05.full_frontier_checked
#print axioms frontier_checked
end C3Split05
