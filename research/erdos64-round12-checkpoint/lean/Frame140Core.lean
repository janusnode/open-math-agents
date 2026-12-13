import FrameCheck
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
def seed140 : Tagged := ([0,1,0,1,0,2,0,2,0,1,0,1,0,2,0,2,0,1,0,1],true)
def turn140 := run true seed140 seed140 12 seed140 33464549533652760337292789249
end Twenty.Framed.Check
