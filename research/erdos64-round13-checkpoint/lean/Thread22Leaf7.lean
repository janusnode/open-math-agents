import Thread22Scan
namespace TwentyTwo.Thread
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem checked7 : scan false 9 9 9 = true := by decide +kernel
theorem checked15 : scan false 9 12 65 = true := by decide +kernel
theorem checked23 : scan true 9 10 9 = true := by decide +kernel
theorem checked31 : scan true 9 14 129 = true := by decide +kernel
end TwentyTwo.Thread
