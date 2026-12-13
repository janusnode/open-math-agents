import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle36 : List Ticket :=
  [⟨333077,[8,2],false⟩,
   ⟨333141,[4],false⟩,
   ⟨337045,[41],false⟩,
   ⟨337061,[2,34,27],false⟩,
   ⟨337173,[0,10,12,11],false⟩,
   ⟨337189,[8],false⟩,
   ⟨337237,[31],false⟩,
   ⟨338085,[2,10,9,7,1,3],false⟩]

lemma bundle36_ok : bundle36.all (fun a => a.passed rating) := by decide +kernel

def bundle37 : List Ticket :=
  [⟨338261,[31],false⟩,
   ⟨338517,[9],false⟩,
   ⟨338581,[7],false⟩,
   ⟨338597,[7,7,2,4,20],false⟩,
   ⟨345429,[2],false⟩,
   ⟨346453,[31],false⟩,
   ⟨346709,[2],false⟩,
   ⟨346773,[7],false⟩]

lemma bundle37_ok : bundle37.all (fun a => a.passed rating) := by decide +kernel

def bundle38 : List Ticket :=
  [⟨348501,[0],false⟩,
   ⟨348757,[6,8,10],false⟩,
   ⟨349525,[6],false⟩,
   ⟨599189,[19,18,20],false⟩,
   ⟨599205,[19,18,20],false⟩,
   ⟨599333,[16,18,6],false⟩,
   ⟨599381,[4],false⟩,
   ⟨600357,[8,7,9],false⟩]

lemma bundle38_ok : bundle38.all (fun a => a.passed rating) := by decide +kernel

def bundle39 : List Ticket :=
  [⟨600405,[31,34,18,14],false⟩,
   ⟨600661,[29,32,43,38],false⟩,
   ⟨608597,[2],false⟩,
   ⟨608853,[29],false⟩,
   ⟨608917,[0,14],false⟩,
   ⟨608933,[0],false⟩,
   ⟨610901,[2,19,8,20],false⟩,
   ⟨610965,[7],false⟩]

lemma bundle39_ok : bundle39.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
