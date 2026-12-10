import FirstTurnMetadata
import CoveredEncodedInput
namespace ThetaThreeFirstTurn.Check
open CoveredContact OddContact Meta
def input : List Char := encodedInput [(64,469252379878388398024632513731774511960525229217077625083253158145848029605870440928574065905548361417188912765315514077187468711188548),(64,274898650998872529425543448756755694248787702448155947179536993133878862879295062381702883492689269752452002444682842350431490421385811),(54,397472226334485865701104901132738710479693644524615243122695652584142693793800552860881142680677959438904192719153)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked_box : PLift (checkEnumeration Targets.targets edges
    (allNecessaryPrune neighbors center lengths) S (rootContact portP center portQ)
    (CoveredContact.faceFunctions faces) input=some []) := ⟨by decide +kernel⟩
theorem checked : checkEnumeration Targets.targets edges
    (allNecessaryPrune neighbors center lengths) S (rootContact portP center portQ)
    (CoveredContact.faceFunctions faces) input=some [] := checked_box.down
#print axioms checked
end ThetaThreeFirstTurn.Check
