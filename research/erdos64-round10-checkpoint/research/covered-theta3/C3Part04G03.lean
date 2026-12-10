import C3Split04Data
namespace C3Part04G03
open CoveredContact C3Split04
open C3Meta04 (edges)
def input024 : List Char := encodedInput [(36,4216389200266426661431292760899038055856145835946239147308352770865229489091)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked024_box : PLift (checkEnumeration targets edges prune (state 24).1 (state 24).2 back input024=some []) := ⟨by decide +kernel⟩
theorem checked024 : checkEnumeration targets edges prune (state 24).1 (state 24).2 back input024=some [] := checked024_box.down
theorem evidence024 : EnumerationEvidence targets edges prune (state 24).1 (state 24).2 back := enumerationEvidence_of_checked checked024
#print axioms checked024
def input025 : List Char := encodedInput [(64,406163708542921848936811568862589048171557043667508498222136011391146096441241888588161636574040102141054103737401382035322551074036174),(64,390642347400070860938764339091516597734096646906900002944121558025530549288822372611740453704441563096505019347933013446921487723042992),(64,297565520480906880905958977665442553937892945771359660366188900962515165288648473270370092367821112605136732987757729788483679087092549),(64,400574705973266113307974355155624747402762271566093442365416744406954620983387735632194628947053770535263775117105794207888526489279285),(64,291835054050673649380196601396759320491565211303334417509812160732499355843874203468016157363219227156443390829730633452570350237934663),(48,72740281133402709839445239448926563944959912383060540994313654563545925317457552809639968876847522371)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked025_box : PLift (checkEnumeration targets edges prune (state 25).1 (state 25).2 back input025=some []) := ⟨by decide +kernel⟩
theorem checked025 : checkEnumeration targets edges prune (state 25).1 (state 25).2 back input025=some [] := checked025_box.down
theorem evidence025 : EnumerationEvidence targets edges prune (state 25).1 (state 25).2 back := enumerationEvidence_of_checked checked025
#print axioms checked025
def input026 : List Char := encodedInput [(36,4216389200266426661431292760899038055856145835946239147308352770865229489091)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked026_box : PLift (checkEnumeration targets edges prune (state 26).1 (state 26).2 back input026=some []) := ⟨by decide +kernel⟩
theorem checked026 : checkEnumeration targets edges prune (state 26).1 (state 26).2 back input026=some [] := checked026_box.down
theorem evidence026 : EnumerationEvidence targets edges prune (state 26).1 (state 26).2 back := enumerationEvidence_of_checked checked026
#print axioms checked026
def input027 : List Char := encodedInput [(18,44204369525542590879235686190430299075)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked027_box : PLift (checkEnumeration targets edges prune (state 27).1 (state 27).2 back input027=some []) := ⟨by decide +kernel⟩
theorem checked027 : checkEnumeration targets edges prune (state 27).1 (state 27).2 back input027=some [] := checked027_box.down
theorem evidence027 : EnumerationEvidence targets edges prune (state 27).1 (state 27).2 back := enumerationEvidence_of_checked checked027
#print axioms checked027
def input028 : List Char := encodedInput [(18,51583508765969871619837896856131363779)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked028_box : PLift (checkEnumeration targets edges prune (state 28).1 (state 28).2 back input028=some []) := ⟨by decide +kernel⟩
theorem checked028 : checkEnumeration targets edges prune (state 28).1 (state 28).2 back input028=some [] := checked028_box.down
theorem evidence028 : EnumerationEvidence targets edges prune (state 28).1 (state 28).2 back := enumerationEvidence_of_checked checked028
#print axioms checked028
def input029 : List Char := encodedInput [(64,390738763202557776097661125683737398802368448336910524118207350704067740371483576798828129639000918720158911914277613517433571608636355),(42,16793485518615217414559659007554340822529958856213141384682031061744696796817693892272965)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked029_box : PLift (checkEnumeration targets edges prune (state 29).1 (state 29).2 back input029=some []) := ⟨by decide +kernel⟩
theorem checked029 : checkEnumeration targets edges prune (state 29).1 (state 29).2 back input029=some [] := checked029_box.down
theorem evidence029 : EnumerationEvidence targets edges prune (state 29).1 (state 29).2 back := enumerationEvidence_of_checked checked029
#print axioms checked029
def input030 : List Char := encodedInput [(18,44204353363000329238189954047746515907)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked030_box : PLift (checkEnumeration targets edges prune (state 30).1 (state 30).2 back input030=some []) := ⟨by decide +kernel⟩
theorem checked030 : checkEnumeration targets edges prune (state 30).1 (state 30).2 back input030=some [] := checked030_box.down
theorem evidence030 : EnumerationEvidence targets edges prune (state 30).1 (state 30).2 back := enumerationEvidence_of_checked checked030
#print axioms checked030
def input031 : List Char := encodedInput [(18,44204353363000309168132401851754357699)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked031_box : PLift (checkEnumeration targets edges prune (state 31).1 (state 31).2 back input031=some []) := ⟨by decide +kernel⟩
theorem checked031 : checkEnumeration targets edges prune (state 31).1 (state 31).2 back input031=some [] := checked031_box.down
theorem evidence031 : EnumerationEvidence targets edges prune (state 31).1 (state 31).2 back := enumerationEvidence_of_checked checked031
#print axioms checked031
end C3Part04G03
