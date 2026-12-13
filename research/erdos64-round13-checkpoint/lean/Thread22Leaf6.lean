import Thread22Scan
namespace TwentyTwo.Thread
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem checked6 : scan false 9 7 9 = true := by decide +kernel
theorem checked14 : scan false 9 10 65 = true := by decide +kernel
theorem checked22 : scan true 9 7 9 = true := by decide +kernel
theorem checked30 : scan true 9 11 129 = true := by decide +kernel
end TwentyTwo.Thread
