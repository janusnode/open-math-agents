import FrameStar
import FrameRow201
import FrameRow202
namespace TwentyTwo.Framed
open Trim
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
def data1X2 : List ℕ := [311992074496, 329175798016, 294850728192, 294842372352, 569702920448, 294832410880, 346355192064, 569699766528, 294816092416, 294816383232, 294816092416, 294812445345, 569700084385, 312007105185, 294812445345, 844607658625, 294828378785, 569704688257, 294811576961, 294828657313, 294811912833, 294828448417, 294843058817, 842987508736, 314026599616, 293347104386, 2217524021442, 293633327106, 1948911141856, 293370233600]
theorem check1X2 : Chart.batch true (chunk1N2.drop 2) data1X2 = true := by decide +kernel
theorem okSheet1N2 : Covered true chunk1N2 := by
  rw [← List.take_append_drop 2 chunk1N2]
  apply Covered.append
  exact Covered.byRows (Check.cons Check.done201 (
    Check.cons Check.done202 (Check.nil true)))
  exact Chart.covered check1X2
end TwentyTwo.Framed
