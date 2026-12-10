import C3Prefix03StageData
namespace C3PrefixFallback03
open CoveredContact C3Split03 C3Meta03
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later11_box : PLift (enumerateStates prune (earlyState 11).1 (earlyState 11).2 second=later 11) := ⟨by decide +kernel⟩
theorem later11_checked : enumerateStates prune (earlyState 11).1 (earlyState 11).2 second=later 11 := later11_box.down
#print axioms later11_checked
end C3PrefixFallback03
