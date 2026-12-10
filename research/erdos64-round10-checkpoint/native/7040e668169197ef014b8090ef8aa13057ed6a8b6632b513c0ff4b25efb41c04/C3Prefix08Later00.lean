import C3Prefix08StageData
namespace C3PrefixFallback08
open CoveredContact C3Split08 C3Meta08
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later00_box : PLift (enumerateStates prune (earlyState 0).1 (earlyState 0).2 second=later 0) := ⟨by decide +kernel⟩
theorem later00_checked : enumerateStates prune (earlyState 0).1 (earlyState 0).2 second=later 0 := later00_box.down
#print axioms later00_checked
end C3PrefixFallback08
