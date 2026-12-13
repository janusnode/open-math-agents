import FrameCheck
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
def seed102 : Tagged := ([0,1,0,2,0,1,0,2,0,1,0,2,0,1,0,2,0,1,0,2],false)
def turn102 := run false seed102 seed102 12 seed102 33425863907416085004445353473
end Twenty.Framed.Check
