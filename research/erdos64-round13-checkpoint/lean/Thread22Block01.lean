import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle4 : List Ticket :=
  [⟨37141,[28,19],false⟩,
   ⟨37157,[28,26,10],false⟩,
   ⟨37161,[3,28],false⟩,
   ⟨37189,[31],false⟩,
   ⟨37193,[31],false⟩,
   ⟨37205,[31],false⟩,
   ⟨37381,[21,6],false⟩,
   ⟨37413,[29,6],false⟩]

lemma bundle4_ok : bundle4.all (fun a => a.passed rating) := by decide +kernel

def bundle5 : List Ticket :=
  [⟨37417,[28,3],false⟩,
   ⟨37445,[0,25],false⟩,
   ⟨37449,[3,5,7],false⟩,
   ⟨37461,[0,25],false⟩,
   ⟨37525,[32],false⟩,
   ⟨37541,[32],false⟩,
   ⟨37545,[32],false⟩,
   ⟨37957,[10],false⟩]

lemma bundle5_ok : bundle5.all (fun a => a.passed rating) := by decide +kernel

def bundle6 : List Ticket :=
  [⟨37973,[10],false⟩,
   ⟨38037,[35],false⟩,
   ⟨38053,[35],false⟩,
   ⟨38057,[3],false⟩,
   ⟨38165,[35],false⟩,
   ⟨38181,[35],false⟩,
   ⟨38213,[6],false⟩,
   ⟨38229,[35],false⟩]

lemma bundle6_ok : bundle6.all (fun a => a.passed rating) := by decide +kernel

def bundle7 : List Ticket :=
  [⟨41045,[0],false⟩,
   ⟨41509,[12,19],false⟩,
   ⟨41541,[12,19],false⟩,
   ⟨41557,[0],false⟩,
   ⟨41621,[32],false⟩,
   ⟨41637,[32],false⟩,
   ⟨42069,[12,41],false⟩,
   ⟨42133,[21,41],false⟩]

lemma bundle7_ok : bundle7.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
