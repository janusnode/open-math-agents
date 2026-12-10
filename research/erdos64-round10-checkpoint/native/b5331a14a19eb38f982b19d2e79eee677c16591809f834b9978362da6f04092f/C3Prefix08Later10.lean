import C3Prefix08StageData
namespace C3PrefixFallback08
open CoveredContact C3Split08 C3Meta08
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later10_box : PLift (enumerateStates prune (earlyState 10).1 (earlyState 10).2 second=later 10) := ⟨by decide +kernel⟩
theorem later10_checked : enumerateStates prune (earlyState 10).1 (earlyState 10).2 second=later 10 := later10_box.down
#print axioms later10_checked
end C3PrefixFallback08
