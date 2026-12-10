import C3Split05Data
namespace C3Split05
open CoveredContact
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def frontier_checked_box : PLift (enumerateStates prune S (rootContact portP center portQ) front=frontier) := ⟨by decide +kernel⟩
theorem frontier_checked : enumerateStates prune S (rootContact portP center portQ) front=frontier := frontier_checked_box.down
#print axioms frontier_checked
end C3Split05
