import C3Prefix07StageData
namespace C3PrefixFallback07
open CoveredContact C3Split07 C3Meta07
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later09_box : PLift (enumerateStates prune (earlyState 9).1 (earlyState 9).2 second=later 9) := ⟨by decide +kernel⟩
theorem later09_checked : enumerateStates prune (earlyState 9).1 (earlyState 9).2 second=later 9 := later09_box.down
#print axioms later09_checked
end C3PrefixFallback07
