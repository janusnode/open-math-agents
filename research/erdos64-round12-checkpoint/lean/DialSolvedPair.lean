import DialPPair
import DialPair
namespace Twenty.Dial

theorem solvedPair : Solved .pair := resolve PPair.root (Denials.cons CPair.e0 (Denials.cons CPair.e1 (Denials.cons CPair.e2 (Denials.cons CPair.e3 (Denials.cons CPair.e4 (Denials.cons CPair.e5 (Denials.cons CPair.e6 (Denials.cons CPair.e7 (Denials.cons CPair.e8 (Denials.cons CPair.e9 (Denials.nil)))))))))))

end Twenty.Dial
#print axioms Twenty.Dial.solvedPair
