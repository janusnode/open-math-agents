import C3Prefix01StageData
namespace C3PrefixFallback01
open CoveredContact C3Split01 C3Meta01
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later05_box : PLift (enumerateStates prune (earlyState 5).1 (earlyState 5).2 second=later 5) := ⟨by decide +kernel⟩
theorem later05_checked : enumerateStates prune (earlyState 5).1 (earlyState 5).2 second=later 5 := later05_box.down
#print axioms later05_checked
end C3PrefixFallback01
