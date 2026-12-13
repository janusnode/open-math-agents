import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle20 : List Ticket :=
  [⟨76101,[6],false⟩,
   ⟨76117,[31],false⟩,
   ⟨76325,[9],false⟩,
   ⟨76357,[6,21,27],false⟩,
   ⟨76373,[9],false⟩,
   ⟨76437,[7],false⟩,
   ⟨76453,[5],false⟩,
   ⟨76457,[5],false⟩]

lemma bundle20_ok : bundle20.all (fun a => a.passed rating) := by decide +kernel

def bundle21 : List Ticket :=
  [⟨82245,[0],false⟩,
   ⟨82261,[0],false⟩,
   ⟨83013,[0],false⟩,
   ⟨83029,[0,25],false⟩,
   ⟨83093,[39,14],false⟩,
   ⟨83109,[0],false⟩,
   ⟨83221,[33],false⟩,
   ⟨83237,[33],false⟩]

lemma bundle21_ok : bundle21.all (fun a => a.passed rating) := by decide +kernel

def bundle22 : List Ticket :=
  [⟨83269,[6],false⟩,
   ⟨83285,[33],false⟩,
   ⟨84117,[0,27],false⟩,
   ⟨84133,[0],false⟩,
   ⟨84245,[0,27],false⟩,
   ⟨84261,[8,7,9],false⟩,
   ⟨84309,[31],false⟩,
   ⟨84565,[29],false⟩]

lemma bundle22_ok : bundle22.all (fun a => a.passed rating) := by decide +kernel

def bundle23 : List Ticket :=
  [⟨84629,[7],false⟩,
   ⟨84645,[5],false⟩,
   ⟨86101,[0],false⟩,
   ⟨86293,[12],false⟩,
   ⟨86357,[31],false⟩,
   ⟨86613,[2],false⟩,
   ⟨86677,[12],false⟩,
   ⟨87125,[2],false⟩]

lemma bundle23_ok : bundle23.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
