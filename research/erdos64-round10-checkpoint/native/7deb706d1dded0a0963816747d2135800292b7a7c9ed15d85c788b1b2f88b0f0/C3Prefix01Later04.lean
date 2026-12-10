import C3Prefix01StageData
namespace C3PrefixFallback01
open CoveredContact C3Split01 C3Meta01
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later04_box : PLift (enumerateStates prune (earlyState 4).1 (earlyState 4).2 second=later 4) := ⟨by decide +kernel⟩
theorem later04_checked : enumerateStates prune (earlyState 4).1 (earlyState 4).2 second=later 4 := later04_box.down
#print axioms later04_checked
end C3PrefixFallback01
