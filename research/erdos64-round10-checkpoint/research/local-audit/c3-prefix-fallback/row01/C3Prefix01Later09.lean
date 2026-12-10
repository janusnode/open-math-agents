import C3Prefix01StageData
namespace C3PrefixFallback01
open CoveredContact C3Split01 C3Meta01
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later09_box : PLift (enumerateStates prune (earlyState 9).1 (earlyState 9).2 second=later 9) := ⟨by decide +kernel⟩
theorem later09_checked : enumerateStates prune (earlyState 9).1 (earlyState 9).2 second=later 9 := later09_box.down
#print axioms later09_checked
end C3PrefixFallback01
