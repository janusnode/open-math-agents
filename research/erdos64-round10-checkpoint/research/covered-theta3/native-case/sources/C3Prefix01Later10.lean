import C3Prefix01StageData
namespace C3PrefixFallback01
open CoveredContact C3Split01 C3Meta01
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def later10_box : PLift (enumerateStates prune (earlyState 10).1 (earlyState 10).2 second=later 10) := ⟨by decide +kernel⟩
theorem later10_checked : enumerateStates prune (earlyState 10).1 (earlyState 10).2 second=later 10 := later10_box.down
#print axioms later10_checked
end C3PrefixFallback01
