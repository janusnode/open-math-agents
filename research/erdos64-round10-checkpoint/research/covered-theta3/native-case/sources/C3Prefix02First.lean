import C3Prefix02StageData
namespace C3PrefixFallback02
open CoveredContact C3Split02 C3Meta02
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def early_checked_box : PLift (enumerateStates prune S (rootContact portP center portQ) first=earlyFrontier) := ⟨by decide +kernel⟩
theorem early_checked : enumerateStates prune S (rootContact portP center portQ) first=earlyFrontier := early_checked_box.down
#print axioms early_checked
end C3PrefixFallback02
