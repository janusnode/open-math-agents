import C3Prefix09StageData
namespace C3PrefixFallback09
open CoveredContact C3Split09 C3Meta09
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later04_box : PLift (enumerateStates prune (earlyState 4).1 (earlyState 4).2 second=later 4) := ⟨by decide +kernel⟩
theorem later04_checked : enumerateStates prune (earlyState 4).1 (earlyState 4).2 second=later 4 := later04_box.down
#print axioms later04_checked
end C3PrefixFallback09
