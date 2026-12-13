import DialTree
namespace Twenty.Dial.PTriple
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def pool : List Word := [raw 20 0x0 0,raw 20 0x88888 0,raw 20 0xccccc 0]
theorem root : Covered .triple pool [] :=
  tree_ok (n:=20) (q:=0x4428e1470a3851c3c0054000f00022800008e000023006ec021f800008e00002300d3c03b3800008e0000230138c0547800008e000023019dc06dba0001ba0b42d05aa0b43e82d282d0cd05f505a11d05ed000f20d020005a0000230058c01ef0094e00002300d0c03cb010be0000230147c05a30181e00002301bcc077301f5fc16305dc16582df05e60b0e0b360b5e0b860bae0bd60bfe0b13059382cec1650b324b188ec8000a0046c01a7008cc02bf00d1c03cf0115c04df0159c05ef019dc06fb01dfc08030220c0903025ec120b067ac1a47) (by decide +kernel) (by decide)
end Twenty.Dial.PTriple
#print axioms Twenty.Dial.PTriple.root
