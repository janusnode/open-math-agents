import C3Split08Data
namespace C3Terminal08G03
open CoveredContact C3Split08
open C3Meta08 (edges)
def input017 : List Char := encodedInput [(64,635313554082319854201737123539099426604123031917450021586503112503010770965685574835858926620809293368994447353134023408127875656461251),(64,280397149734945411682313751447640322295588681843884818015235112008004673579437042018642562982899866848093836034374604294266504525492974),(64,469657588362716979832538458036980494148348260018026997826620723325936589238935927466248835957763094897802616750708675065509584231537074),(64,446350390764638417758862953454372988102156726351096099776093678472600644371271716327003632548531979504056414408705864083189219009260115),(64,480698683798726820591028111544045200272353458822886331358688063519103720742707469273888773803170527389886255583699866195256403803089615),(64,507704723870420894109724483310507453819088782853752265814682948357359437561280910742911348088799102365430651914385489042234338410815809),(64,377679827306794321228474564607542525218372395820037609015010978976841894673276949849629771318395448441281879483834080625306664227780056),(64,646738171637818574944103108380073537808417799279614026744782796016727384331565896465252071455381102710005407571725776042798069488296899),(64,406163709110076731310725358644050771017933150082883857367312838280762373903656070521292728908811567806441673464794496277259545570881776),(64,566545800328735404054473294943982664591492577429580403385244106448845389201746146974579418689262505668537070405864610052215882856292656),(64,280397149734945411682313755616575759679791482341721313632448699207078891326455739236023398918012320101490112934183497028945651101709028),(50,1191747401807608604147517467913491809702318255385623061688794272052201980563812682758245099014308741585330)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked017_box : PLift (checkEnumeration [] edges prune (state 17).1 (state 17).2 back input017=some []) := ⟨by decide +kernel⟩
theorem checked017 : checkEnumeration [] edges prune (state 17).1 (state 17).2 back input017=some [] := checked017_box.down
theorem evidence017 : EnumerationEvidence [] edges prune (state 17).1 (state 17).2 back := enumerationEvidence_of_checked checked017
#print axioms checked017
def input018 : List Char := encodedInput [(18,49563418453802922463551399932271010755)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked018_box : PLift (checkEnumeration [] edges prune (state 18).1 (state 18).2 back input018=some []) := ⟨by decide +kernel⟩
theorem checked018 : checkEnumeration [] edges prune (state 18).1 (state 18).2 back input018=some [] := checked018_box.down
theorem evidence018 : EnumerationEvidence [] edges prune (state 18).1 (state 18).2 back := enumerationEvidence_of_checked checked018
#print axioms checked018
def input019 : List Char := encodedInput [(36,4216389336038244646976088723085893183608694036990098019050559583042908464067)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked019_box : PLift (checkEnumeration [] edges prune (state 19).1 (state 19).2 back input019=some []) := ⟨by decide +kernel⟩
theorem checked019 : checkEnumeration [] edges prune (state 19).1 (state 19).2 back input019=some [] := checked019_box.down
theorem evidence019 : EnumerationEvidence [] edges prune (state 19).1 (state 19).2 back := enumerationEvidence_of_checked checked019
#print axioms checked019
def input020 : List Char := encodedInput [(18,44204353235736268085981736164605567939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked020_box : PLift (checkEnumeration [] edges prune (state 20).1 (state 20).2 back input020=some []) := ⟨by decide +kernel⟩
theorem checked020 : checkEnumeration [] edges prune (state 20).1 (state 20).2 back input020=some [] := checked020_box.down
theorem evidence020 : EnumerationEvidence [] edges prune (state 20).1 (state 20).2 back := enumerationEvidence_of_checked checked020
#print axioms checked020
def input021 : List Char := encodedInput [(54,319907257241040639923862342767323542489707117804599139940134160335231901243713798393691557570752653204334626743235)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked021_box : PLift (checkEnumeration [] edges prune (state 21).1 (state 21).2 back input021=some []) := ⟨by decide +kernel⟩
theorem checked021 : checkEnumeration [] edges prune (state 21).1 (state 21).2 back input021=some [] := checked021_box.down
theorem evidence021 : EnumerationEvidence [] edges prune (state 21).1 (state 21).2 back := enumerationEvidence_of_checked checked021
#print axioms checked021
def input022 : List Char := encodedInput [(18,44204353235736268085981736164605567939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked022_box : PLift (checkEnumeration [] edges prune (state 22).1 (state 22).2 back input022=some []) := ⟨by decide +kernel⟩
theorem checked022 : checkEnumeration [] edges prune (state 22).1 (state 22).2 back input022=some [] := checked022_box.down
theorem evidence022 : EnumerationEvidence [] edges prune (state 22).1 (state 22).2 back := enumerationEvidence_of_checked checked022
#print axioms checked022
def input023 : List Char := encodedInput [(18,44204353235736268085981736164605567939)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def checked023_box : PLift (checkEnumeration [] edges prune (state 23).1 (state 23).2 back input023=some []) := ⟨by decide +kernel⟩
theorem checked023 : checkEnumeration [] edges prune (state 23).1 (state 23).2 back input023=some [] := checked023_box.down
theorem evidence023 : EnumerationEvidence [] edges prune (state 23).1 (state 23).2 back := enumerationEvidence_of_checked checked023
#print axioms checked023
end C3Terminal08G03
