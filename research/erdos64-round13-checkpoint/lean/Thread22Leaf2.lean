import Thread22Scan
namespace TwentyTwo.Thread
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem checked2 : scan false 9 6 5 = true := by decide +kernel
theorem checked10 : scan false 9 8 17 = true := by decide +kernel
theorem checked18 : scan true 9 6 5 = true := by decide +kernel
theorem checked26 : scan true 9 8 17 = true := by decide +kernel
end TwentyTwo.Thread
