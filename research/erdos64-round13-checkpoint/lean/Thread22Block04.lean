import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle16 : List Ticket :=
  [⟨74277,[29,10],false⟩,
   ⟨74281,[29,19],false⟩,
   ⟨74309,[12,28],false⟩,
   ⟨74313,[6,21,31],false⟩,
   ⟨74325,[0],false⟩,
   ⟨74377,[13,21,1],false⟩,
   ⟨74389,[27],false⟩,
   ⟨74405,[5],false⟩]

lemma bundle16_ok : bundle16.all (fun a => a.passed rating) := by decide +kernel

def bundle17 : List Ticket :=
  [⟨74409,[30],false⟩,
   ⟨74773,[16,1,20],false⟩,
   ⟨74821,[30,3],false⟩,
   ⟨74825,[10,21,4],false⟩,
   ⟨74837,[29],false⟩,
   ⟨74901,[30,28,20],false⟩,
   ⟨74917,[30],false⟩,
   ⟨74921,[30],false⟩]

lemma bundle17_ok : bundle17.all (fun a => a.passed rating) := by decide +kernel

def bundle18 : List Ticket :=
  [⟨75013,[8],false⟩,
   ⟨75029,[8],false⟩,
   ⟨75045,[33],false⟩,
   ⟨75049,[3,8],false⟩,
   ⟨75077,[33],false⟩,
   ⟨75081,[6],false⟩,
   ⟨75093,[33],false⟩,
   ⟨75813,[28,29,27],false⟩]

lemma bundle18_ok : bundle18.all (fun a => a.passed rating) := by decide +kernel

def bundle19 : List Ticket :=
  [⟨75817,[2,19],false⟩,
   ⟨75925,[30,28,20],false⟩,
   ⟨75941,[30],false⟩,
   ⟨75945,[30],false⟩,
   ⟨76037,[10,5],false⟩,
   ⟨76053,[27],false⟩,
   ⟨76069,[39,40,9],false⟩,
   ⟨76073,[8,21,9],false⟩]

lemma bundle19_ok : bundle19.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
