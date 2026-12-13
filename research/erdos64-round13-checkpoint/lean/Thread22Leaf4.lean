import Thread22Scan
namespace TwentyTwo.Thread
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem checked4 : scan false 9 5 9 = true := by decide +kernel
theorem checked12 : scan false 9 8 65 = true := by decide +kernel
theorem checked20 : scan true 9 5 9 = true := by decide +kernel
theorem checked28 : scan true 9 9 129 = true := by decide +kernel
end TwentyTwo.Thread
