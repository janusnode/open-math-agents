import FrameStar
namespace TwentyTwo.Framed
open Trim
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
def data0X35 : List ℕ := [293705836098, 2221927997633, 570708260577, 658565706977, 2217347789376, 2223818957538, 293216991552, 293631783360, 414816401505, 1689139569253, 293281804513, 570707732161, 293282083009, 568224719937, 568225248321, 846407447904, 846394595232, 295854974308, 568224724033]
theorem check0X35 : Chart.batch false chunk0N35 data0X35 = true := by decide +kernel
theorem okSheet0N35 : Covered false chunk0N35 := by
  exact Chart.covered check0X35
end TwentyTwo.Framed
