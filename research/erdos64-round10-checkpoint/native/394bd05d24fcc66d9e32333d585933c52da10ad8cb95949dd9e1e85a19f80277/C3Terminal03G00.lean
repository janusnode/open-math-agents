import C3Split03Data
namespace C3Terminal03G00
open CoveredContact C3Split03
open C3Meta03 (edges)
def input000 : List Char := encodedInput [(64,303294955860373314629123527693192719641588286422660848173674039352333826052930325126541076805644768427636204858840190144599625575443395),(64,280397149905482286948529186315407277609718632902089111628621378972240783447659991032607299218841622592570860012875939638842902862570934),(64,428296163287715105832569452410623349861928444820912487323937404511797752679491107106551139600761623570721644218912559629734895348947378),(64,446350390764638417762585975336208716987085380697417125604473987234990520868197492930400586669537187382077777360800519029232803050054732),(64,481459467387033102608934797549223491250471218674438113416505081124317880643465720632835337295908993167006232495510979851801909687348053),(64,513383151403980322942141302794777609358239814868306612632401347757804644368991186108525490789771217034408836980000267551522589481427265),(64,377689179650644744362305862717608387525142883758690228461077008963277223080533681888790205157852753208972859521930180850466144531115097),(64,503681239018519836958582486683223684420512033609358335677411402368294949469994812088311825531867191834495167289144342336565122654020547),(62,26899957653623856082052908174879891735068201390315404121486154470626756225681106524709930702209575417778828143957656100478220151639)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked000_box : PLift (checkEnumeration [] edges prune (state 0).1 (state 0).2 back input000=some []) := ⟨by decide +kernel⟩
theorem checked000 : checkEnumeration [] edges prune (state 0).1 (state 0).2 back input000=some [] := checked000_box.down
theorem evidence000 : EnumerationEvidence [] edges prune (state 0).1 (state 0).2 back := enumerationEvidence_of_checked checked000
#print axioms checked000
def input001 : List Char := encodedInput [(36,4216389200268085122717411394622740292040424312507846339960040966059952186307)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked001_box : PLift (checkEnumeration [] edges prune (state 1).1 (state 1).2 back input001=some []) := ⟨by decide +kernel⟩
theorem checked001 : checkEnumeration [] edges prune (state 1).1 (state 1).2 back input001=some [] := checked001_box.down
theorem evidence001 : EnumerationEvidence [] edges prune (state 1).1 (state 1).2 back := enumerationEvidence_of_checked checked001
#print axioms checked001
def input002 : List Char := encodedInput [(18,44204369844953468275474182101390861251)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked002_box : PLift (checkEnumeration [] edges prune (state 2).1 (state 2).2 back input002=some []) := ⟨by decide +kernel⟩
theorem checked002 : checkEnumeration [] edges prune (state 2).1 (state 2).2 back input002=some [] := checked002_box.down
theorem evidence002 : EnumerationEvidence [] edges prune (state 2).1 (state 2).2 back := enumerationEvidence_of_checked checked002
#print axioms checked002
def input003 : List Char := encodedInput [(18,49563416857152668837892461934490166211)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked003_box : PLift (checkEnumeration [] edges prune (state 3).1 (state 3).2 back input003=some []) := ⟨by decide +kernel⟩
theorem checked003 : checkEnumeration [] edges prune (state 3).1 (state 3).2 back input003=some [] := checked003_box.down
theorem evidence003 : EnumerationEvidence [] edges prune (state 3).1 (state 3).2 back := enumerationEvidence_of_checked checked003
#print axioms checked003
def input004 : List Char := encodedInput [(18,49563416857152625156002495390271939523)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked004_box : PLift (checkEnumeration [] edges prune (state 4).1 (state 4).2 back input004=some []) := ⟨by decide +kernel⟩
theorem checked004 : checkEnumeration [] edges prune (state 4).1 (state 4).2 back input004=some [] := checked004_box.down
theorem evidence004 : EnumerationEvidence [] edges prune (state 4).1 (state 4).2 back := enumerationEvidence_of_checked checked004
#print axioms checked004
def input005 : List Char := encodedInput [(18,51583507168559398934650347146967802819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked005_box : PLift (checkEnumeration [] edges prune (state 5).1 (state 5).2 back input005=some []) := ⟨by decide +kernel⟩
theorem checked005 : checkEnumeration [] edges prune (state 5).1 (state 5).2 back input005=some [] := checked005_box.down
theorem evidence005 : EnumerationEvidence [] edges prune (state 5).1 (state 5).2 back := enumerationEvidence_of_checked checked005
#print axioms checked005
def input006 : List Char := encodedInput [(18,51583507168559398934650347146967802819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked006_box : PLift (checkEnumeration [] edges prune (state 6).1 (state 6).2 back input006=some []) := ⟨by decide +kernel⟩
theorem checked006 : checkEnumeration [] edges prune (state 6).1 (state 6).2 back input006=some [] := checked006_box.down
theorem evidence006 : EnumerationEvidence [] edges prune (state 6).1 (state 6).2 back := enumerationEvidence_of_checked checked006
#print axioms checked006
def input007 : List Char := encodedInput [(18,49563416857152625156002495390271939523)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked007_box : PLift (checkEnumeration [] edges prune (state 7).1 (state 7).2 back input007=some []) := ⟨by decide +kernel⟩
theorem checked007 : checkEnumeration [] edges prune (state 7).1 (state 7).2 back input007=some [] := checked007_box.down
theorem evidence007 : EnumerationEvidence [] edges prune (state 7).1 (state 7).2 back := enumerationEvidence_of_checked checked007
#print axioms checked007
end C3Terminal03G00
