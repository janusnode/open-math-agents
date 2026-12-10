import C3Split01Data
namespace C3Part01G01
open CoveredContact C3Split01
open C3Meta01 (edges)
def input001 : List Char := encodedInput [(64,400574704885951347452028804723465328505598614032329811064080462411943033878818931918733117202066163577354817247780210752365073303086019),(64,406163708543421331307151578659181997920552813049092773481491316062776109648173538433037593089346883881683243937189080297616288465185879),(52,19525590536760567479477751822242110520451539145757234683312194061778729676626812702625391412798555961628072112)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked001_box : PLift (checkEnumeration targets edges prune (state 1).1 (state 1).2 back input001=some []) := ⟨by decide +kernel⟩
theorem checked001 : checkEnumeration targets edges prune (state 1).1 (state 1).2 back input001=some [] := checked001_box.down
theorem evidence001 : EnumerationEvidence targets edges prune (state 1).1 (state 1).2 back := enumerationEvidence_of_checked checked001
#print axioms checked001
def input002 : List Char := encodedInput [(64,400574704885951347452028804723462668672014107590891528828090898189511394558726243260142615067174703854642562757035121653711892518806467),(26,3185260579245833015848013140507114499233629867896894919)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked002_box : PLift (checkEnumeration targets edges prune (state 2).1 (state 2).2 back input002=some []) := ⟨by decide +kernel⟩
theorem checked002 : checkEnumeration targets edges prune (state 2).1 (state 2).2 back input002=some [] := checked002_box.down
theorem evidence002 : EnumerationEvidence targets edges prune (state 2).1 (state 2).2 back := enumerationEvidence_of_checked checked002
#print axioms checked002
def input003 : List Char := encodedInput [(36,4216389200210262987267400967675913591916387166429715815297093036182260687811)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked003_box : PLift (checkEnumeration targets edges prune (state 3).1 (state 3).2 back input003=some []) := ⟨by decide +kernel⟩
theorem checked003 : checkEnumeration targets edges prune (state 3).1 (state 3).2 back input003=some [] := checked003_box.down
theorem evidence003 : EnumerationEvidence targets edges prune (state 3).1 (state 3).2 back := enumerationEvidence_of_checked checked003
#print axioms checked003
def input004 : List Char := encodedInput [(18,49563416857152625174594489348057211843)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked004_box : PLift (checkEnumeration targets edges prune (state 4).1 (state 4).2 back input004=some []) := ⟨by decide +kernel⟩
theorem checked004 : checkEnumeration targets edges prune (state 4).1 (state 4).2 back input004=some [] := checked004_box.down
theorem evidence004 : EnumerationEvidence targets edges prune (state 4).1 (state 4).2 back := enumerationEvidence_of_checked checked004
#print axioms checked004
def input005 : List Char := encodedInput [(36,4216389200210762428802621667393623381396301515069927373395056130572331803587)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked005_box : PLift (checkEnumeration targets edges prune (state 5).1 (state 5).2 back input005=some []) := ⟨by decide +kernel⟩
theorem checked005 : checkEnumeration targets edges prune (state 5).1 (state 5).2 back input005=some [] := checked005_box.down
theorem evidence005 : EnumerationEvidence targets edges prune (state 5).1 (state 5).2 back := enumerationEvidence_of_checked checked005
#print axioms checked005
def input006 : List Char := encodedInput [(36,3760584910742067419842662114156484999580073180200019517579970745234721891267)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked006_box : PLift (checkEnumeration targets edges prune (state 6).1 (state 6).2 back input006=some []) := ⟨by decide +kernel⟩
theorem checked006 : checkEnumeration targets edges prune (state 6).1 (state 6).2 back input006=some [] := checked006_box.down
theorem evidence006 : EnumerationEvidence targets edges prune (state 6).1 (state 6).2 back := enumerationEvidence_of_checked checked006
#print axioms checked006
def input007 : List Char := encodedInput [(18,49563416857152625174594489348057211843)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked007_box : PLift (checkEnumeration targets edges prune (state 7).1 (state 7).2 back input007=some []) := ⟨by decide +kernel⟩
theorem checked007 : checkEnumeration targets edges prune (state 7).1 (state 7).2 back input007=some [] := checked007_box.down
theorem evidence007 : EnumerationEvidence targets edges prune (state 7).1 (state 7).2 back := enumerationEvidence_of_checked checked007
#print axioms checked007
def input008 : List Char := encodedInput [(64,400574704885951347452028804723462388703921335365365209147805827133976664152889375401644159705268155120875985457744982404186874854515651),(44,270972002291432884463698358774124929570755890253076928581105352247325232609706550744988412999)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked008_box : PLift (checkEnumeration targets edges prune (state 8).1 (state 8).2 back input008=some []) := ⟨by decide +kernel⟩
theorem checked008 : checkEnumeration targets edges prune (state 8).1 (state 8).2 back input008=some [] := checked008_box.down
theorem evidence008 : EnumerationEvidence targets edges prune (state 8).1 (state 8).2 back := enumerationEvidence_of_checked checked008
#print axioms checked008
end C3Part01G01
