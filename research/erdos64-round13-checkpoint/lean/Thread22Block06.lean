import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle24 : List Ticket :=
  [⟨87381,[6],false⟩,
   ⟨279621,[17,7],false⟩,
   ⟨279625,[17,11],false⟩,
   ⟨279637,[2],false⟩,
   ⟨279689,[7,6,1],false⟩,
   ⟨279701,[27,2],false⟩,
   ⟨279717,[17,22],false⟩,
   ⟨279721,[3],false⟩]

lemma bundle24_ok : bundle24.all (fun a => a.passed rating) := by decide +kernel

def bundle25 : List Ticket :=
  [⟨279829,[31,1,6],false⟩,
   ⟨279845,[2,4,6],false⟩,
   ⟨279893,[2],false⟩,
   ⟨280713,[0,10,1],false⟩,
   ⟨280725,[27,2],false⟩,
   ⟨280741,[10,40],false⟩,
   ⟨280745,[3],false⟩,
   ⟨280853,[17,22],false⟩]

lemma bundle25_ok : bundle25.all (fun a => a.passed rating) := by decide +kernel

def bundle26 : List Ticket :=
  [⟨280869,[31,32,6],false⟩,
   ⟨280873,[31,21,6],false⟩,
   ⟨280901,[34,26,16],false⟩,
   ⟨280905,[6],false⟩,
   ⟨280917,[2],false⟩,
   ⟨281125,[0],false⟩,
   ⟨281129,[21,6],false⟩,
   ⟨281157,[6,35,27],false⟩]

lemma bundle26_ok : bundle26.all (fun a => a.passed rating) := by decide +kernel

def bundle27 : List Ticket :=
  [⟨281173,[2,27],false⟩,
   ⟨281237,[7],false⟩,
   ⟨281253,[5,2,35,39],false⟩,
   ⟨281257,[3],false⟩,
   ⟨282901,[0],false⟩,
   ⟨282917,[31,29,6],false⟩,
   ⟨282949,[0],false⟩,
   ⟨282965,[0],false⟩]

lemma bundle27_ok : bundle27.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
