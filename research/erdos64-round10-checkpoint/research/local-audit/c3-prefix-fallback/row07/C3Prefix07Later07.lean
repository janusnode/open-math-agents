import C3Prefix07StageData
namespace C3PrefixFallback07
open CoveredContact C3Split07 C3Meta07
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later07_box : PLift (enumerateStates prune (earlyState 7).1 (earlyState 7).2 second=later 7) := ⟨by decide +kernel⟩
theorem later07_checked : enumerateStates prune (earlyState 7).1 (earlyState 7).2 second=later 7 := later07_box.down
#print axioms later07_checked
end C3PrefixFallback07
