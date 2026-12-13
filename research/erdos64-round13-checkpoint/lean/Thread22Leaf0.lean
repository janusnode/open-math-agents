import Thread22Scan
namespace TwentyTwo.Thread
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem checked0 : scan false 9 4 5 = true := by decide +kernel
theorem checked8 : scan false 9 6 17 = true := by decide +kernel
theorem checked16 : scan true 9 4 5 = true := by decide +kernel
theorem checked24 : scan true 9 6 17 = true := by decide +kernel
end TwentyTwo.Thread
