import C3Split09
namespace C3Part09G03
open CoveredContact C3Split09
open C3Meta09 (edges)
def input024 : List Char := encodedInput [(54,319915139653940569861370107495056399470145118470767991093117021974696150485524693987528929280564082278621344703427)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked024 : checkEnumeration targets edges prune (state 24).1 (state 24).2 back input024=some [] := by decide
theorem evidence024 : EnumerationEvidence targets edges prune (state 24).1 (state 24).2 back := enumerationEvidence_of_checked checked024
#print axioms checked024
def input025 : List Char := encodedInput [(64,566941529289291174135729705577715336817558765143162811721699272085699234205627803283668104892756261041436435018083818618835194132310979),(64,280397149734910280465735501931953586449700002375537002130938419190375566122760161829317322593778392931390356903963728078605437438407396),(64,428296328922039207058083175611885645864842992885995504421398364510318529841448602147332248259835907191085195102615895495657191532992946),(4,156394572)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked025 : checkEnumeration targets edges prune (state 25).1 (state 25).2 back input025=some [] := by decide
theorem evidence025 : EnumerationEvidence targets edges prune (state 25).1 (state 25).2 back := enumerationEvidence_of_checked checked025
#print axioms checked025
def input026 : List Char := encodedInput [(18,44204353235736266896166743410339488707)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked026 : checkEnumeration targets edges prune (state 26).1 (state 26).2 back input026=some [] := by decide
theorem evidence026 : EnumerationEvidence targets edges prune (state 26).1 (state 26).2 back := enumerationEvidence_of_checked checked026
#print axioms checked026
def input027 : List Char := encodedInput [(18,44205457109871511468150632929578197955)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked027 : checkEnumeration targets edges prune (state 27).1 (state 27).2 back input027=some [] := by decide
theorem evidence027 : EnumerationEvidence targets edges prune (state 27).1 (state 27).2 back := enumerationEvidence_of_checked checked027
#print axioms checked027
def input028 : List Char := encodedInput [(18,44204353235736266896166743410339488707)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked028 : checkEnumeration targets edges prune (state 28).1 (state 28).2 back input028=some [] := by decide
theorem evidence028 : EnumerationEvidence targets edges prune (state 28).1 (state 28).2 back := enumerationEvidence_of_checked checked028
#print axioms checked028
def input029 : List Char := encodedInput [(64,566545776721104646617115329172695640556065172926043775242887967977355108455290083540794526354977472834199657521375838251500013261433795),(64,280397149734945411682313753541604558694523971944563882460574232548838543434861755891904145155966237443689724159233954323666619314615012),(64,577992056169651918579496104785855361509083185685564720899529690056955728861956907164341890371264746598524225592234964567248873628441010),(22,11866015748833259007746667866396134294099614904)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked029 : checkEnumeration targets edges prune (state 29).1 (state 29).2 back input029=some [] := by decide
theorem evidence029 : EnumerationEvidence targets edges prune (state 29).1 (state 29).2 back := enumerationEvidence_of_checked checked029
#print axioms checked029
def input030 : List Char := encodedInput [(18,44205457169758193524008971805517423555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked030 : checkEnumeration targets edges prune (state 30).1 (state 30).2 back input030=some [] := by decide
theorem evidence030 : EnumerationEvidence targets edges prune (state 30).1 (state 30).2 back := enumerationEvidence_of_checked checked030
#print axioms checked030
def input031 : List Char := encodedInput [(64,629570499517257226532339654737486962349569591914846644886234013034614371982010536473340601828190847871233999191669238851377537426926531),(64,280397149734910280465735507509742220537553918613053006540148224539511476032643963201846143652437937665509981873689992235228233284334308),(14,164674048686492533014295026098)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked031 : checkEnumeration targets edges prune (state 31).1 (state 31).2 back input031=some [] := by decide
theorem evidence031 : EnumerationEvidence targets edges prune (state 31).1 (state 31).2 back := enumerationEvidence_of_checked checked031
#print axioms checked031
end C3Part09G03
