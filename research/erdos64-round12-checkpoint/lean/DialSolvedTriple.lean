import DialPTriple
import DialTriple
namespace Twenty.Dial

theorem solvedTriple : Solved .triple := resolve PTriple.root (Denials.cons CTriple.e0 (Denials.cons CTriple.e1 (Denials.cons CTriple.e2 (Denials.nil))))

end Twenty.Dial
#print axioms Twenty.Dial.solvedTriple
