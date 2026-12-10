import C3Prefix03StageData
namespace C3PrefixFallback03
open CoveredContact C3Split03 C3Meta03
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def early_checked_box : PLift (enumerateStates prune S (rootContact portP center portQ) first=earlyFrontier) := ⟨by decide +kernel⟩
theorem early_checked : enumerateStates prune S (rootContact portP center portQ) first=earlyFrontier := early_checked_box.down
#print axioms early_checked
end C3PrefixFallback03
