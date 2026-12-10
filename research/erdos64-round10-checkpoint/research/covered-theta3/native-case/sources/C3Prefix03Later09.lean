import C3Prefix03StageData
namespace C3PrefixFallback03
open CoveredContact C3Split03 C3Meta03
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later09_box : PLift (enumerateStates prune (earlyState 9).1 (earlyState 9).2 second=later 9) := ⟨by decide +kernel⟩
theorem later09_checked : enumerateStates prune (earlyState 9).1 (earlyState 9).2 second=later 9 := later09_box.down
#print axioms later09_checked
end C3PrefixFallback03
