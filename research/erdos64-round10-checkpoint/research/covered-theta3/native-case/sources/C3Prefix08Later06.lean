import C3Prefix08StageData
namespace C3PrefixFallback08
open CoveredContact C3Split08 C3Meta08
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later06_box : PLift (enumerateStates prune (earlyState 6).1 (earlyState 6).2 second=later 6) := ⟨by decide +kernel⟩
theorem later06_checked : enumerateStates prune (earlyState 6).1 (earlyState 6).2 second=later 6 := later06_box.down
#print axioms later06_checked
end C3PrefixFallback08
