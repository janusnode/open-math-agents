import FrameCheck
namespace Twenty.Framed.Check
set_option maxHeartbeats 100000000
set_option maxRecDepth 16384
def seed122 : Tagged := ([0,1,1,1,0,2,2,2,0,1,1,1,0,2,2,2,0,1,1,1],true)
def turn122 := run false seed122 seed122 12 seed122 24798988736390224815545453089
end Twenty.Framed.Check
