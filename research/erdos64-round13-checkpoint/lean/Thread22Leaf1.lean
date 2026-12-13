import Thread22Scan
namespace TwentyTwo.Thread
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
theorem checked1 : scan false 9 5 5 = true := by decide +kernel
theorem checked9 : scan false 9 7 17 = true := by decide +kernel
theorem checked17 : scan true 9 5 5 = true := by decide +kernel
theorem checked25 : scan true 9 7 17 = true := by decide +kernel
end TwentyTwo.Thread
