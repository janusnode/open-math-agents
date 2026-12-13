import Thread22Scan
namespace TwentyTwo.Thread
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem checked5 : scan false 9 6 9 = true := by decide +kernel
theorem checked13 : scan false 9 9 65 = true := by decide +kernel
theorem checked21 : scan true 9 6 9 = true := by decide +kernel
theorem checked29 : scan true 9 10 129 = true := by decide +kernel
end TwentyTwo.Thread
