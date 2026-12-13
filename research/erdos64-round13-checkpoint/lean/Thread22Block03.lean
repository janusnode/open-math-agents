import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle12 : List Ticket :=
  [⟨69973,[31],false⟩,
   ⟨70153,[9,8,10],false⟩,
   ⟨70181,[0,25],false⟩,
   ⟨70185,[29,19],false⟩,
   ⟨70213,[0,25],false⟩,
   ⟨70217,[0,21,31],false⟩,
   ⟨70225,[21,26],false⟩,
   ⟨70229,[0],false⟩]

lemma bundle12_ok : bundle12.all (fun a => a.passed rating) := by decide +kernel

def bundle13 : List Ticket :=
  [⟨70281,[35,36,25],false⟩,
   ⟨70289,[4,6,20],false⟩,
   ⟨70293,[32],false⟩,
   ⟨70309,[5],false⟩,
   ⟨70313,[5],false⟩,
   ⟨70677,[10],false⟩,
   ⟨70725,[40,28],false⟩,
   ⟨70729,[35],false⟩]

lemma bundle13_ok : bundle13.all (fun a => a.passed rating) := by decide +kernel

def bundle14 : List Ticket :=
  [⟨70737,[4],false⟩,
   ⟨70741,[0],false⟩,
   ⟨70793,[35],false⟩,
   ⟨70805,[0,35],false⟩,
   ⟨70821,[5],false⟩,
   ⟨70825,[30],false⟩,
   ⟨70917,[8],false⟩,
   ⟨70933,[8],false⟩]

lemma bundle14_ok : bundle14.all (fun a => a.passed rating) := by decide +kernel

def bundle15 : List Ticket :=
  [⟨70949,[8],false⟩,
   ⟨70953,[8],false⟩,
   ⟨70981,[6],false⟩,
   ⟨70985,[6],false⟩,
   ⟨70993,[6],false⟩,
   ⟨70997,[33],false⟩,
   ⟨73877,[0],false⟩,
   ⟨73893,[0],false⟩]

lemma bundle15_ok : bundle15.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
