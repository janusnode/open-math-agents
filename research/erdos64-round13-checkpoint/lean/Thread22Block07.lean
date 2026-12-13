import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle28 : List Ticket :=
  [⟨283173,[0],false⟩,
   ⟨283221,[2],false⟩,
   ⟨283285,[27],false⟩,
   ⟨283301,[5,12],false⟩,
   ⟨283733,[2],false⟩,
   ⟨283797,[10],false⟩,
   ⟨283989,[6],false⟩,
   ⟨297237,[14,19],false⟩]

lemma bundle28_ok : bundle28.all (fun a => a.passed rating) := by decide +kernel

def bundle29 : List Ticket :=
  [⟨297253,[29,37],false⟩,
   ⟨297257,[3,28],false⟩,
   ⟨297285,[35,28],false⟩,
   ⟨297301,[31],false⟩,
   ⟨297509,[29,19],false⟩,
   ⟨297557,[2],false⟩,
   ⟨297621,[0],false⟩,
   ⟨299301,[0,25],false⟩]

lemma bundle29_ok : bundle29.all (fun a => a.passed rating) := by decide +kernel

def bundle30 : List Ticket :=
  [⟨299305,[3],false⟩,
   ⟨299333,[0,6],false⟩,
   ⟨299349,[0],false⟩,
   ⟨299557,[15,29,40],false⟩,
   ⟨299589,[0],false⟩,
   ⟨299593,[0,21,1],false⟩,
   ⟨299605,[6,33,31],false⟩,
   ⟨299669,[0],false⟩]

lemma bundle30_ok : bundle30.all (fun a => a.passed rating) := by decide +kernel

def bundle31 : List Ticket :=
  [⟨299685,[42,19],false⟩,
   ⟨299689,[35,21,10],false⟩,
   ⟨300117,[0,27],false⟩,
   ⟨300181,[0,27],false⟩,
   ⟨300197,[0,30],false⟩,
   ⟨300201,[35,10],false⟩,
   ⟨300309,[0],false⟩,
   ⟨300325,[35],false⟩]

lemma bundle31_ok : bundle31.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
