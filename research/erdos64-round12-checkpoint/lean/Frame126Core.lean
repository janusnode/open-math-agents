import FrameCheck
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
def seed126 : Tagged := ([0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1],false)
def turn126 := run true seed126 seed126 12 seed126 33425864387032556863750211099
end Twenty.Framed.Check
