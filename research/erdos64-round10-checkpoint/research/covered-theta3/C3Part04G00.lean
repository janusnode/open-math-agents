import C3Split04Data
namespace C3Part04G00
open CoveredContact C3Split04
open C3Meta04 (edges)
def input000 : List Char := encodedInput [(64,593730665402404355930728305039665601436233442139941332328959939468314964189031478751966208286015397690532152134395784874645762853317571),(64,286119940218444420495986310372874540537333663416010115225585016562563266081127113923304717775217304695710129656647895561771239413052777),(64,577991993017610531485492822945208269384539553276646844083735704324392030557142185142464806565251173547282924250281114117482058469155251),(64,309004472670871183532579350600169526257823453323405004769001856634793289351360397850871553406336821103009031950220719489053803993440966),(64,481414755631377473217332925558653809168971653843495043050357832784343239577498861205677891455913960931865072613174171923402966900300855),(38,61613421842036451843893001678511543173529969531188234899944217575242664214847809)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked000_box : PLift (checkEnumeration targets edges prune (state 0).1 (state 0).2 back input000=some []) := ⟨by decide +kernel⟩
theorem checked000 : checkEnumeration targets edges prune (state 0).1 (state 0).2 back input000=some [] := checked000_box.down
theorem evidence000 : EnumerationEvidence targets edges prune (state 0).1 (state 0).2 back := enumerationEvidence_of_checked checked000
#print axioms checked000
def input001 : List Char := encodedInput [(18,44204369525545482148114823130712384451)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked001_box : PLift (checkEnumeration targets edges prune (state 1).1 (state 1).2 back input001=some []) := ⟨by decide +kernel⟩
theorem checked001 : checkEnumeration targets edges prune (state 1).1 (state 1).2 back input001=some [] := checked001_box.down
theorem evidence001 : EnumerationEvidence targets edges prune (state 1).1 (state 1).2 back := enumerationEvidence_of_checked checked001
#print axioms checked001
def input002 : List Char := encodedInput [(18,44204369525545462078057270934720226243)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked002_box : PLift (checkEnumeration targets edges prune (state 2).1 (state 2).2 back input002=some []) := ⟨by decide +kernel⟩
theorem checked002 : checkEnumeration targets edges prune (state 2).1 (state 2).2 back input002=some [] := checked002_box.down
theorem evidence002 : EnumerationEvidence targets edges prune (state 2).1 (state 2).2 back := enumerationEvidence_of_checked checked002
#print axioms checked002
def input003 : List Char := encodedInput [(18,44204369525542590879235686190430299075)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked003_box : PLift (checkEnumeration targets edges prune (state 3).1 (state 3).2 back input003=some []) := ⟨by decide +kernel⟩
theorem checked003 : checkEnumeration targets edges prune (state 3).1 (state 3).2 back input003=some [] := checked003_box.down
theorem evidence003 : EnumerationEvidence targets edges prune (state 3).1 (state 3).2 back := enumerationEvidence_of_checked checked003
#print axioms checked003
def input004 : List Char := encodedInput [(18,49563418453802849043774482230601851843)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked004_box : PLift (checkEnumeration targets edges prune (state 4).1 (state 4).2 back input004=some []) := ⟨by decide +kernel⟩
theorem checked004 : checkEnumeration targets edges prune (state 4).1 (state 4).2 back input004=some [] := checked004_box.down
theorem evidence004 : EnumerationEvidence targets edges prune (state 4).1 (state 4).2 back := enumerationEvidence_of_checked checked004
#print axioms checked004
def input005 : List Char := encodedInput [(18,44205462225427942713046678226359559107)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked005_box : PLift (checkEnumeration targets edges prune (state 5).1 (state 5).2 back input005=some []) := ⟨by decide +kernel⟩
theorem checked005 : checkEnumeration targets edges prune (state 5).1 (state 5).2 back input005=some [] := checked005_box.down
theorem evidence005 : EnumerationEvidence targets edges prune (state 5).1 (state 5).2 back := enumerationEvidence_of_checked checked005
#print axioms checked005
def input006 : List Char := encodedInput [(18,44205462225427942713046678226359559107)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked006_box : PLift (checkEnumeration targets edges prune (state 6).1 (state 6).2 back input006=some []) := ⟨by decide +kernel⟩
theorem checked006 : checkEnumeration targets edges prune (state 6).1 (state 6).2 back input006=some [] := checked006_box.down
theorem evidence006 : EnumerationEvidence targets edges prune (state 6).1 (state 6).2 back := enumerationEvidence_of_checked checked006
#print axioms checked006
def input007 : List Char := encodedInput [(18,44205462225427942713046678226359559107)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked007_box : PLift (checkEnumeration targets edges prune (state 7).1 (state 7).2 back input007=some []) := ⟨by decide +kernel⟩
theorem checked007 : checkEnumeration targets edges prune (state 7).1 (state 7).2 back input007=some [] := checked007_box.down
theorem evidence007 : EnumerationEvidence targets edges prune (state 7).1 (state 7).2 back := enumerationEvidence_of_checked checked007
#print axioms checked007
end C3Part04G00
