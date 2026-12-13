import FrameCheck
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
def seed121 : Tagged := ([0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1],false)
def turn121 := run false seed121 seed121 12 seed121 24760302519866746323247106561
end Twenty.Framed.Check
