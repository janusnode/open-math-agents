import C3Split07
namespace C3Part07G12
open CoveredContact C3Split07
open C3Meta07 (edges)
def input096 : List Char := encodedInput [(54,319907150915878239235735793246647307608928179821415461693266259042403474773673677073711062894585818563765051597763)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked096 : checkEnumeration targets edges prune (state 96).1 (state 96).2 back input096=some [] := by decide
theorem evidence096 : EnumerationEvidence targets edges prune (state 96).1 (state 96).2 back := enumerationEvidence_of_checked checked096
#print axioms checked096
def input097 : List Char := encodedInput [(18,44205457172255834267332795680460383171)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked097 : checkEnumeration targets edges prune (state 97).1 (state 97).2 back input097=some [] := by decide
theorem evidence097 : EnumerationEvidence targets edges prune (state 97).1 (state 97).2 back := enumerationEvidence_of_checked checked097
#print axioms checked097
def input098 : List Char := encodedInput [(18,44885048397149549703200880790514492355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked098 : checkEnumeration targets edges prune (state 98).1 (state 98).2 back input098=some [] := by decide
theorem evidence098 : EnumerationEvidence targets edges prune (state 98).1 (state 98).2 back := enumerationEvidence_of_checked checked098
#print axioms checked098
def input099 : List Char := encodedInput [(54,319915139653940638146206139521957549431171756745595504200158998350122258574602325645468291728980121052046405936067)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked099 : checkEnumeration targets edges prune (state 99).1 (state 99).2 back input099=some [] := by decide
theorem evidence099 : EnumerationEvidence targets edges prune (state 99).1 (state 99).2 back := enumerationEvidence_of_checked checked099
#print axioms checked099
def input100 : List Char := encodedInput [(54,319915139653940569794620990052834912790477159319927708358570742218011576912303488041428516801606968680630484476867)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked100 : checkEnumeration targets edges prune (state 100).1 (state 100).2 back input100=some [] := by decide
theorem evidence100 : EnumerationEvidence targets edges prune (state 100).1 (state 100).2 back := enumerationEvidence_of_checked checked100
#print axioms checked100
def input101 : List Char := encodedInput [(18,49563416857159141807794532334707680195)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked101 : checkEnumeration targets edges prune (state 101).1 (state 101).2 back input101=some [] := by decide
theorem evidence101 : EnumerationEvidence targets edges prune (state 101).1 (state 101).2 back := enumerationEvidence_of_checked checked101
#print axioms checked101
def input102 : List Char := encodedInput [(64,566897166576664200980939883196838679576592726993181463489073875034802761718944631290997654950466108443908089054901607665521207456574403),(64,280397149734910276840751051595382569325721497389302705599975937335200085076137668668793181256780076448440758984219456277935875108510692),(64,469657588444165165665920479472412843467503098676985341003614231004255466466962496518471863348542895487349224642419066977844927262677426),(64,291835054050684058121922696821306862896734262863661399963621818352786805607355595086034859957488678476979933536286906557916465318619731),(64,326174016442038711529076081796258418232796530756233652438085908215552824918728325013235941553688643801134345759715882065075412531241539),(2,8513)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked102 : checkEnumeration targets edges prune (state 102).1 (state 102).2 back input102=some [] := by decide
theorem evidence102 : EnumerationEvidence targets edges prune (state 102).1 (state 102).2 back := enumerationEvidence_of_checked checked102
#print axioms checked102
def input103 : List Char := encodedInput [(18,44885048397149549703200880790514492355)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem checked103 : checkEnumeration targets edges prune (state 103).1 (state 103).2 back input103=some [] := by decide
theorem evidence103 : EnumerationEvidence targets edges prune (state 103).1 (state 103).2 back := enumerationEvidence_of_checked checked103
#print axioms checked103
end C3Part07G12
