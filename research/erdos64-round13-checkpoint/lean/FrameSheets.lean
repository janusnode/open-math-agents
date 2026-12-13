import FrameSheet0N0
import FrameSheet0N1
import FrameSheet0N2
import FrameSheet0N3
import FrameSheet0N4
import FrameSheet0N5
import FrameSheet0N6
import FrameSheet0N7
import FrameSheet0N8
import FrameSheet0N9
import FrameSheet0N10
import FrameSheet0N11
import FrameSheet0N12
import FrameSheet0N13
import FrameSheet0N14
import FrameSheet0N15
import FrameSheet0N16
import FrameSheet0N17
import FrameSheet0N18
import FrameSheet0N19
import FrameSheet0N20
import FrameSheet0N21
import FrameSheet0N22
import FrameSheet0N23
import FrameSheet0N24
import FrameSheet0N25
import FrameSheet0N26
import FrameSheet0N27
import FrameSheet0N28
import FrameSheet0N29
import FrameSheet0N30
import FrameSheet0N31
import FrameSheet0N32
import FrameSheet0N33
import FrameSheet0N34
import FrameSheet0N35
import FrameSheet1N0
import FrameSheet1N1
import FrameSheet1N2
import FrameSheet1N3
import FrameSheet1N4
import FrameSheet1N5
import FrameSheet1N6
import FrameSheet1N7
import FrameSheet1N8
import FrameSheet1N9
import FrameSheet1N10
import FrameSheet1N11
import FrameSheet1N12
import FrameSheet1N13
import FrameSheet1N14
import FrameSheet1N15
import FrameSheet1N16
import FrameSheet1N17
import FrameSheet1N18
import FrameSheet1N19
import FrameSheet1N20
import FrameSheet1N21
import FrameSheet1N22
import FrameSheet1N23
import FrameSheet1N24
import FrameSheet1N25
import FrameSheet1N26
import FrameSheet1N27
import FrameSheet1N28
import FrameSheet1N29
import FrameSheet1N30
import FrameSheet1N31
import FrameSheet1N32
import FrameSheet1N33
import FrameSheet1N34
namespace TwentyTwo.Framed
open Trim
private theorem combine {t : Bool} {w : List Tagged} {ws : List (List Tagged)}
    (h : Covered t w) (k : Covered t ws.flatten) : Covered t (w::ws).flatten :=
  h.append k
private theorem empty (t : Bool) : Covered t ([] : List (List Tagged)).flatten := by
  intro V F G _ _ f R π x U F2 hd hg odd no rep w mem
  simp at mem
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem sheets (t : Bool) : Covered t (table t).flatten := by
  cases t
  · exact (combine okSheet0N0 (
      combine okSheet0N1 (
      combine okSheet0N2 (
      combine okSheet0N3 (
      combine okSheet0N4 (
      combine okSheet0N5 (
      combine okSheet0N6 (
      combine okSheet0N7 (
      combine okSheet0N8 (
      combine okSheet0N9 (
      combine okSheet0N10 (
      combine okSheet0N11 (
      combine okSheet0N12 (
      combine okSheet0N13 (
      combine okSheet0N14 (
      combine okSheet0N15 (
      combine okSheet0N16 (
      combine okSheet0N17 (
      combine okSheet0N18 (
      combine okSheet0N19 (
      combine okSheet0N20 (
      combine okSheet0N21 (
      combine okSheet0N22 (
      combine okSheet0N23 (
      combine okSheet0N24 (
      combine okSheet0N25 (
      combine okSheet0N26 (
      combine okSheet0N27 (
      combine okSheet0N28 (
      combine okSheet0N29 (
      combine okSheet0N30 (
      combine okSheet0N31 (
      combine okSheet0N32 (
      combine okSheet0N33 (
      combine okSheet0N34 (
      combine okSheet0N35 (empty false)))))))))))))))))))))))))))))))))))))
  · exact (combine okSheet1N0 (
      combine okSheet1N1 (
      combine okSheet1N2 (
      combine okSheet1N3 (
      combine okSheet1N4 (
      combine okSheet1N5 (
      combine okSheet1N6 (
      combine okSheet1N7 (
      combine okSheet1N8 (
      combine okSheet1N9 (
      combine okSheet1N10 (
      combine okSheet1N11 (
      combine okSheet1N12 (
      combine okSheet1N13 (
      combine okSheet1N14 (
      combine okSheet1N15 (
      combine okSheet1N16 (
      combine okSheet1N17 (
      combine okSheet1N18 (
      combine okSheet1N19 (
      combine okSheet1N20 (
      combine okSheet1N21 (
      combine okSheet1N22 (
      combine okSheet1N23 (
      combine okSheet1N24 (
      combine okSheet1N25 (
      combine okSheet1N26 (
      combine okSheet1N27 (
      combine okSheet1N28 (
      combine okSheet1N29 (
      combine okSheet1N30 (
      combine okSheet1N31 (
      combine okSheet1N32 (
      combine okSheet1N33 (
      combine okSheet1N34 (empty true))))))))))))))))))))))))))))))))))))
end TwentyTwo.Framed
