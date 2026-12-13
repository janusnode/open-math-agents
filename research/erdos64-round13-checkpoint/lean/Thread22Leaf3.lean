import Thread22Scan
namespace TwentyTwo.Thread
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem checked3 : scan false 9 8 5 = true := by decide +kernel
theorem checked11 : scan false 9 10 17 = true := by decide +kernel
theorem checked19 : scan true 9 9 5 = true := by decide +kernel
theorem checked27 : scan true 9 11 17 = true := by decide +kernel
end TwentyTwo.Thread
