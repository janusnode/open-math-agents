import C3Prefix04StageData
namespace C3PrefixFallback04
open CoveredContact C3Split04 C3Meta04
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later08_box : PLift (enumerateStates prune (earlyState 8).1 (earlyState 8).2 second=later 8) := ⟨by decide +kernel⟩
theorem later08_checked : enumerateStates prune (earlyState 8).1 (earlyState 8).2 second=later 8 := later08_box.down
#print axioms later08_checked
end C3PrefixFallback04
