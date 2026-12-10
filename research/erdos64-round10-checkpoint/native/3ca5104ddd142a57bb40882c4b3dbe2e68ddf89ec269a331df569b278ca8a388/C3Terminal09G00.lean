import C3Split09Data
namespace C3Terminal09G00
open CoveredContact C3Split09
open C3Meta09 (edges)
def input000 : List Char := encodedInput [(64,566545776721104646617115329172695640556065172926043775242887967977355116745572402857572834340555641269094205131045078807452384022506435),(64,309011101980302940578986956826939446729012409438813961321013327599303014015200814284597684305906221219908548395598855569116671549256420),(64,469657588344372676698609059416064843957417244947190068627382288870605544797040444837491700183815711497351368785475347293267468158393399),(64,291835054050673649380196186668641696988304405480298338059370916954473568874340400769153986828245273743928584151210292250409544629381715),(64,326189959294279267043286629131921093257414573175898353213351651232779742387308681725626140767094921747679898614801215714274450807216820),(64,303281332662281456142856307794743464423901006404262878363228023860668600692885644108974329951885322623878087606090391270700873627525441),(64,423467277092984952217905032940722512812102895643687720434170066421888795330672888962730265096980519420444933469905089996969180401498225)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked000_box : PLift (checkEnumeration [] edges prune (state 0).1 (state 0).2 back input000=some []) := ⟨by decide +kernel⟩
theorem checked000 : checkEnumeration [] edges prune (state 0).1 (state 0).2 back input000=some [] := checked000_box.down
theorem evidence000 : EnumerationEvidence [] edges prune (state 0).1 (state 0).2 back := enumerationEvidence_of_checked checked000
#print axioms checked000
def input001 : List Char := encodedInput [(18,44205457169758193524008971805517423555)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked001_box : PLift (checkEnumeration [] edges prune (state 1).1 (state 1).2 back input001=some []) := ⟨by decide +kernel⟩
theorem checked001 : checkEnumeration [] edges prune (state 1).1 (state 1).2 back input001=some [] := checked001_box.down
theorem evidence001 : EnumerationEvidence [] edges prune (state 1).1 (state 1).2 back := enumerationEvidence_of_checked checked001
#print axioms checked001
def input002 : List Char := encodedInput [(54,319915139653940681346083908275795952414247133510523684453043440255509977274079249169052310715374458188560608273347)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked002_box : PLift (checkEnumeration [] edges prune (state 2).1 (state 2).2 back input002=some []) := ⟨by decide +kernel⟩
theorem checked002 : checkEnumeration [] edges prune (state 2).1 (state 2).2 back input002=some [] := checked002_box.down
theorem evidence002 : EnumerationEvidence [] edges prune (state 2).1 (state 2).2 back := enumerationEvidence_of_checked checked002
#print axioms checked002
def input003 : List Char := encodedInput [(18,44205457109876044939974187788983346115)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked003_box : PLift (checkEnumeration [] edges prune (state 3).1 (state 3).2 back input003=some []) := ⟨by decide +kernel⟩
theorem checked003 : checkEnumeration [] edges prune (state 3).1 (state 3).2 back input003=some [] := checked003_box.down
theorem evidence003 : EnumerationEvidence [] edges prune (state 3).1 (state 3).2 back := enumerationEvidence_of_checked checked003
#print axioms checked003
def input004 : List Char := encodedInput [(18,44205457109871511468150632929578197955)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked004_box : PLift (checkEnumeration [] edges prune (state 4).1 (state 4).2 back input004=some []) := ⟨by decide +kernel⟩
theorem checked004 : checkEnumeration [] edges prune (state 4).1 (state 4).2 back input004=some [] := checked004_box.down
theorem evidence004 : EnumerationEvidence [] edges prune (state 4).1 (state 4).2 back := enumerationEvidence_of_checked checked004
#print axioms checked004
def input005 : List Char := encodedInput [(54,319907151740104304376026144370383785649612475322344237141149610237764755995640692036311866257529718597305754198979)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked005_box : PLift (checkEnumeration [] edges prune (state 5).1 (state 5).2 back input005=some []) := ⟨by decide +kernel⟩
theorem checked005 : checkEnumeration [] edges prune (state 5).1 (state 5).2 back input005=some [] := checked005_box.down
theorem evidence005 : EnumerationEvidence [] edges prune (state 5).1 (state 5).2 back := enumerationEvidence_of_checked checked005
#print axioms checked005
def input006 : List Char := encodedInput [(36,3760584394042662071590524470483249202136649419160179075199653262199922369475)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked006_box : PLift (checkEnumeration [] edges prune (state 6).1 (state 6).2 back input006=some []) := ⟨by decide +kernel⟩
theorem checked006 : checkEnumeration [] edges prune (state 6).1 (state 6).2 back input006=some [] := checked006_box.down
theorem evidence006 : EnumerationEvidence [] edges prune (state 6).1 (state 6).2 back := enumerationEvidence_of_checked checked006
#print axioms checked006
def input007 : List Char := encodedInput [(36,3760584394042276406459902312817119131234487540135569213009321837060044891075)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked007_box : PLift (checkEnumeration [] edges prune (state 7).1 (state 7).2 back input007=some []) := ⟨by decide +kernel⟩
theorem checked007 : checkEnumeration [] edges prune (state 7).1 (state 7).2 back input007=some [] := checked007_box.down
theorem evidence007 : EnumerationEvidence [] edges prune (state 7).1 (state 7).2 back := enumerationEvidence_of_checked checked007
#print axioms checked007
end C3Terminal09G00
