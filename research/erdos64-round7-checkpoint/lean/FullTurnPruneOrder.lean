import FullTurnFastCompatibility
namespace FullTurnCertificate

def metricFirstPrune {U : Type*} [DecidableEq U]
    (neighbors : U → Finset U) (oracle : U → U → Option (List U))
    (state : PartialState U) : Bool :=
  metricPruneBool oracle state.2 && degreePruneBool neighbors state.2

theorem extensionPruneBool_metricFirst {U : Type*} [DecidableEq U]
    (neighbors : U → Finset U) (oracle : U → U → Option (List U)) :
    extensionPruneBool neighbors oracle=metricFirstPrune neighbors oracle := by
  funext state
  exact Bool.and_comm _ _

#print axioms extensionPruneBool_metricFirst
end FullTurnCertificate
