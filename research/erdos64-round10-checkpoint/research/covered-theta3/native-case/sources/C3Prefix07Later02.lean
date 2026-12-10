import C3Prefix07StageData
namespace C3PrefixFallback07
open CoveredContact C3Split07 C3Meta07
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later02_box : PLift (enumerateStates prune (earlyState 2).1 (earlyState 2).2 second=later 2) := ⟨by decide +kernel⟩
theorem later02_checked : enumerateStates prune (earlyState 2).1 (earlyState 2).2 second=later 2 := later02_box.down
#print axioms later02_checked
end C3PrefixFallback07
