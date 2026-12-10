import C3Prefix05EarlyData
namespace C3PrefixFallback05
open CoveredContact C3Split05 C3Meta05
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later01_box : PLift (enumerateStates prune (earlyState 1).1 (earlyState 1).2 second=later 1) := ⟨by decide +kernel⟩
theorem later01_checked : enumerateStates prune (earlyState 1).1 (earlyState 1).2 second=later 1 := later01_box.down
#print axioms later01_checked
end C3PrefixFallback05
