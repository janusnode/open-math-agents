import DialPTwist
import DialTwist
namespace Twenty.Dial

theorem solvedTwist : Solved .twisted := resolve PTwist.root (Denials.cons CTwist.e0 (Denials.cons CTwist.e1 (Denials.cons CTwist.e2 (Denials.nil))))

end Twenty.Dial
#print axioms Twenty.Dial.solvedTwist
