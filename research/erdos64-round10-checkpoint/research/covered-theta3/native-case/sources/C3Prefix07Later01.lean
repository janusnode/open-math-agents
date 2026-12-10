import C3Prefix07StageData
namespace C3PrefixFallback07
open CoveredContact C3Split07 C3Meta07
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later01_box : PLift (enumerateStates prune (earlyState 1).1 (earlyState 1).2 second=later 1) := ⟨by decide +kernel⟩
theorem later01_checked : enumerateStates prune (earlyState 1).1 (earlyState 1).2 second=later 1 := later01_box.down
#print axioms later01_checked
end C3PrefixFallback07
