import FrameCheck
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
def seed0 : Tagged := ([0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1],false)
def turn0 := run false seed0 seed0 12 seed0 33425863907416085004445353473
end Twenty.Framed.Check
