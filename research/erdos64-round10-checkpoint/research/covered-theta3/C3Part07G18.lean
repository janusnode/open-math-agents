import C3Split07
namespace C3Part07G18
open CoveredContact C3Split07
open C3Meta07 (edges)
def input144 : List Char := encodedInput [(18,44205457172255834267332795680460383171)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked144 : checkEnumeration targets edges prune (state 144).1 (state 144).2 back input144=some [] := by decide
theorem evidence144 : EnumerationEvidence targets edges prune (state 144).1 (state 144).2 back := enumerationEvidence_of_checked checked144
#print axioms checked144
def input145 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked145 : checkEnumeration targets edges prune (state 145).1 (state 145).2 back input145=some [] := by decide
theorem evidence145 : EnumerationEvidence targets edges prune (state 145).1 (state 145).2 back := enumerationEvidence_of_checked checked145
#print axioms checked145
def input146 : List Char := encodedInput [(54,319915139653940569794620990052834912790477159319927708358570742218011576912303488041428516801606968680630484476867)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked146 : checkEnumeration targets edges prune (state 146).1 (state 146).2 back input146=some [] := by decide
theorem evidence146 : EnumerationEvidence targets edges prune (state 146).1 (state 146).2 back := enumerationEvidence_of_checked checked146
#print axioms checked146
def input147 : List Char := encodedInput [(64,555711818556619742576189089746688442690401988864702037970316067675484344428959571707062386867601033649551606751077561024432261284244419),(64,376930417975992526293400252750427836705186614682257564685886239721391105377770114783403558670387128854561355746325903266600843098777946),(14,184638115978104036785763785921)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked147 : checkEnumeration targets edges prune (state 147).1 (state 147).2 back input147=some [] := by decide
theorem evidence147 : EnumerationEvidence targets edges prune (state 147).1 (state 147).2 back := enumerationEvidence_of_checked checked147
#print axioms checked147
def input148 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked148 : checkEnumeration targets edges prune (state 148).1 (state 148).2 back input148=some [] := by decide
theorem evidence148 : EnumerationEvidence targets edges prune (state 148).1 (state 148).2 back := enumerationEvidence_of_checked checked148
#print axioms checked148
def input149 : List Char := encodedInput [(18,44205457109871509897015362746596467651)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked149 : checkEnumeration targets edges prune (state 149).1 (state 149).2 back input149=some [] := by decide
theorem evidence149 : EnumerationEvidence targets edges prune (state 149).1 (state 149).2 back := enumerationEvidence_of_checked checked149
#print axioms checked149
def input150 : List Char := encodedInput [(18,51583507168325457398193953379367805891)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked150 : checkEnumeration targets edges prune (state 150).1 (state 150).2 back input150=some [] := by decide
theorem evidence150 : EnumerationEvidence targets edges prune (state 150).1 (state 150).2 back := enumerationEvidence_of_checked checked150
#print axioms checked150
end C3Part07G18
