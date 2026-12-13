import FrameStar
import FrameRow128
import FrameRow129
import FrameRow130
import FrameRow131
import FrameRow132
import FrameRow133
import FrameRow134
import FrameRow135
import FrameRow136
namespace TwentyTwo.Framed
open Trim
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
def data0X4 : List ℕ := [312034784992, 293741459136, 312011171552, 294839870819, 363559888227, 293761918275, 1686394955488, 569688286944, 1669206669024, 346373551808, 294819423968, 294842316512, 310940038848, 294846686944, 346380019424, 346373568192, 294840399552, 294839871200, 312022169185, 293764130401, 844590048865, 844589524577, 329172186721]
theorem check0X4 : Chart.batch false (chunk0N4.drop 9) data0X4 = true := by decide +kernel
theorem okSheet0N4 : Covered false chunk0N4 := by
  rw [← List.take_append_drop 9 chunk0N4]
  apply Covered.append
  exact Covered.byRows (Check.cons Check.done128 (
    Check.cons Check.done129 (
    Check.cons Check.done130 (
    Check.cons Check.done131 (
    Check.cons Check.done132 (
    Check.cons Check.done133 (
    Check.cons Check.done134 (
    Check.cons Check.done135 (
    Check.cons Check.done136 (Check.nil false))))))))))
  exact Chart.covered check0X4
end TwentyTwo.Framed
