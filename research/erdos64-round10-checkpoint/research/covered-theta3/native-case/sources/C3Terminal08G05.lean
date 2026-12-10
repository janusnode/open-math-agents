import C3Split08Data
namespace C3Terminal08G05
open CoveredContact C3Split08
open C3Meta08 (edges)
def input030 : List Char := encodedInput [(18,44205457172253416415693566422110970819)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked030_box : PLift (checkEnumeration [] edges prune (state 30).1 (state 30).2 back input030=some []) := ⟨by decide +kernel⟩
theorem checked030 : checkEnumeration [] edges prune (state 30).1 (state 30).2 back input030=some [] := checked030_box.down
theorem evidence030 : EnumerationEvidence [] edges prune (state 30).1 (state 30).2 back := enumerationEvidence_of_checked checked030
#print axioms checked030
def input031 : List Char := encodedInput [(64,635293289765922588402509501613558287113462369519918661614580675130763388323236729814215536807864680692624837122837746683457798887189443),(64,280397149734945411682313751447640322295588681843884818015235112008004673579437042018642562982899866848093836034374604294266504525492974),(64,578349678709106853679091638004833584175523781089771997826556448585672558185391282257345958703894937905231929300899120400680187499190706),(4,139484390)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked031_box : PLift (checkEnumeration [] edges prune (state 31).1 (state 31).2 back input031=some []) := ⟨by decide +kernel⟩
theorem checked031 : checkEnumeration [] edges prune (state 31).1 (state 31).2 back input031=some [] := checked031_box.down
theorem evidence031 : EnumerationEvidence [] edges prune (state 31).1 (state 31).2 back := enumerationEvidence_of_checked checked031
#print axioms checked031
def input032 : List Char := encodedInput [(64,560820497988080069898276992391317569090982696146806755329927312414498224663630440783979362418573693762258918327301568163945539949046723),(24,329929497943295307369339740005230129488524006224483)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked032_box : PLift (checkEnumeration [] edges prune (state 32).1 (state 32).2 back input032=some []) := ⟨by decide +kernel⟩
theorem checked032 : checkEnumeration [] edges prune (state 32).1 (state 32).2 back input032=some [] := checked032_box.down
theorem evidence032 : EnumerationEvidence [] edges prune (state 32).1 (state 32).2 back := enumerationEvidence_of_checked checked032
#print axioms checked032
def input033 : List Char := encodedInput [(64,430889460069945455480520912013921822242684923170057730917852485054549234587442701252630990885969730073100296611491548451610624267135939),(64,291835054050684058125026643475099753297058076483697792021603914787769427146294392323375168221394757141780865793576964817778353271628876),(64,480698683797064033233984695398066998505608047445144891829668566104529120232653952118066866915495978834294241913904438408378377706319028),(64,469342453541170234309353294848983455005798109222431788557468794723610481863450668039097900600805786482800000501586401962540697528623425),(64,377689133216082674170448429784766542149336730459217755592068021569026986070170657981756528270257095828479962234867573259964086954471642),(64,428296162456204297047116100892680897631732122430659879507493127965374426439776362342044190465802296517466209436361929921920810294715331),(64,406163708542089022525798188858123221724492089203349698683473823566864175816924118558962153272975112737044344000543534172296556301431024),(52,19526070535518840783052346819416987388799530441433843723110767056073088271201934043952013029910031602778151088)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked033_box : PLift (checkEnumeration [] edges prune (state 33).1 (state 33).2 back input033=some []) := ⟨by decide +kernel⟩
theorem checked033 : checkEnumeration [] edges prune (state 33).1 (state 33).2 back input033=some [] := checked033_box.down
theorem evidence033 : EnumerationEvidence [] edges prune (state 33).1 (state 33).2 back := enumerationEvidence_of_checked checked033
#print axioms checked033
def input034 : List Char := encodedInput [(54,319915139653940687389529650289327921378091506752452275536507764453612338935126829586321652940663722459651742901187)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked034_box : PLift (checkEnumeration [] edges prune (state 34).1 (state 34).2 back input034=some []) := ⟨by decide +kernel⟩
theorem checked034 : checkEnumeration [] edges prune (state 34).1 (state 34).2 back input034=some [] := checked034_box.down
theorem evidence034 : EnumerationEvidence [] edges prune (state 34).1 (state 34).2 back := enumerationEvidence_of_checked checked034
#print axioms checked034
def input035 : List Char := encodedInput [(18,44205457109876196890777096923177034691)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked035_box : PLift (checkEnumeration [] edges prune (state 35).1 (state 35).2 back input035=some []) := ⟨by decide +kernel⟩
theorem checked035 : checkEnumeration [] edges prune (state 35).1 (state 35).2 back input035=some [] := checked035_box.down
theorem evidence035 : EnumerationEvidence [] edges prune (state 35).1 (state 35).2 back := enumerationEvidence_of_checked checked035
#print axioms checked035
def input036 : List Char := encodedInput [(18,44205457109871512303226090235125048259)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked036_box : PLift (checkEnumeration [] edges prune (state 36).1 (state 36).2 back input036=some []) := ⟨by decide +kernel⟩
theorem checked036 : checkEnumeration [] edges prune (state 36).1 (state 36).2 back input036=some [] := checked036_box.down
theorem evidence036 : EnumerationEvidence [] edges prune (state 36).1 (state 36).2 back := enumerationEvidence_of_checked checked036
#print axioms checked036
def input037 : List Char := encodedInput [(54,319915139652696141727128116504359967610861580195551512589313635722906680737436550175231802475978540055218424128451)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked037_box : PLift (checkEnumeration [] edges prune (state 37).1 (state 37).2 back input037=some []) := ⟨by decide +kernel⟩
theorem checked037 : checkEnumeration [] edges prune (state 37).1 (state 37).2 back input037=some [] := checked037_box.down
theorem evidence037 : EnumerationEvidence [] edges prune (state 37).1 (state 37).2 back := enumerationEvidence_of_checked checked037
#print axioms checked037
end C3Terminal08G05
