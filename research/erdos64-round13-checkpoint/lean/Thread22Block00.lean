import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle0 : List Ticket :=
  [⟨33041,[21,1],false⟩,
   ⟨33045,[0],false⟩,
   ⟨33061,[0],false⟩,
   ⟨33065,[3],false⟩,
   ⟨33093,[0],false⟩,
   ⟨33109,[0],false⟩,
   ⟨34833,[10,1],true⟩,
   ⟨34837,[0],false⟩]

lemma bundle0_ok : bundle0.all (fun a => a.passed rating) := by decide +kernel

def bundle1 : List Ticket :=
  [⟨34953,[27,33],false⟩,
   ⟨34961,[31,8],false⟩,
   ⟨34965,[31,8],false⟩,
   ⟨34981,[0],false⟩,
   ⟨34985,[3],false⟩,
   ⟨35093,[7,30],false⟩,
   ⟨35109,[39,12],false⟩,
   ⟨35113,[0,21,33],false⟩]

lemma bundle1_ok : bundle1.all (fun a => a.passed rating) := by decide +kernel

def bundle2 : List Ticket :=
  [⟨35141,[6],false⟩,
   ⟨35145,[31],false⟩,
   ⟨35153,[31],false⟩,
   ⟨35157,[31],false⟩,
   ⟨35333,[9],false⟩,
   ⟨35365,[21,19],false⟩,
   ⟨35369,[29,41],false⟩,
   ⟨35397,[35,19],false⟩]

lemma bundle2_ok : bundle2.all (fun a => a.passed rating) := by decide +kernel

def bundle3 : List Ticket :=
  [⟨35401,[35,19],false⟩,
   ⟨35409,[4],false⟩,
   ⟨35413,[2],false⟩,
   ⟨35465,[7],false⟩,
   ⟨35477,[7],false⟩,
   ⟨35493,[32],false⟩,
   ⟨35497,[32],false⟩,
   ⟨36901,[0,25],false⟩]

lemma bundle3_ok : bundle3.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
