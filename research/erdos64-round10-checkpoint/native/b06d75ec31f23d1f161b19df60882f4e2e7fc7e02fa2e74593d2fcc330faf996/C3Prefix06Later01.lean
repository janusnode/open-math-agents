import C3Prefix06StageData
namespace C3PrefixFallback06
open CoveredContact C3Split06 C3Meta06
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later01_box : PLift (enumerateStates prune (earlyState 1).1 (earlyState 1).2 second=later 1) := ⟨by decide +kernel⟩
theorem later01_checked : enumerateStates prune (earlyState 1).1 (earlyState 1).2 second=later 1 := later01_box.down
#print axioms later01_checked
end C3PrefixFallback06
