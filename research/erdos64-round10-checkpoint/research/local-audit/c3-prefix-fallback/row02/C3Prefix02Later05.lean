import C3Prefix02StageData
namespace C3PrefixFallback02
open CoveredContact C3Split02 C3Meta02
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later05_box : PLift (enumerateStates prune (earlyState 5).1 (earlyState 5).2 second=later 5) := ⟨by decide +kernel⟩
theorem later05_checked : enumerateStates prune (earlyState 5).1 (earlyState 5).2 second=later 5 := later05_box.down
#print axioms later05_checked
end C3PrefixFallback02
