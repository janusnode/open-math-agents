import C3Prefix07StageData
namespace C3PrefixFallback07
open CoveredContact C3Split07 C3Meta07
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later03_box : PLift (enumerateStates prune (earlyState 3).1 (earlyState 3).2 second=later 3) := ⟨by decide +kernel⟩
theorem later03_checked : enumerateStates prune (earlyState 3).1 (earlyState 3).2 second=later 3 := later03_box.down
#print axioms later03_checked
end C3PrefixFallback07
