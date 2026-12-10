import C3Prefix08StageData
namespace C3PrefixFallback08
open CoveredContact C3Split08 C3Meta08
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def early_checked_box : PLift (enumerateStates prune S (rootContact portP center portQ) first=earlyFrontier) := ⟨by decide +kernel⟩
theorem early_checked : enumerateStates prune S (rootContact portP center portQ) first=earlyFrontier := early_checked_box.down
#print axioms early_checked
end C3PrefixFallback08
