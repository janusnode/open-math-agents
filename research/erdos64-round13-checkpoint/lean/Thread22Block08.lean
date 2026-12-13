import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle32 : List Ticket :=
  [⟨300329,[35,10],false⟩,
   ⟨300357,[6,0],false⟩,
   ⟨300361,[6,10],false⟩,
   ⟨300373,[0,6],false⟩,
   ⟨303701,[0],false⟩,
   ⟨303765,[42,19],false⟩,
   ⟨303781,[42,35],false⟩,
   ⟨303785,[3,30],false⟩]

lemma bundle32_ok : bundle32.all (fun a => a.passed rating) := by decide +kernel

def bundle33 : List Ticket :=
  [⟨304213,[2,6,1,20],false⟩,
   ⟨304277,[41,31,29],false⟩,
   ⟨304293,[38],false⟩,
   ⟨304297,[3,30],false⟩,
   ⟨304405,[0],false⟩,
   ⟨304421,[38,0],false⟩,
   ⟨304425,[3],false⟩,
   ⟨304453,[6,31],false⟩]

lemma bundle33_ok : bundle33.all (fun a => a.passed rating) := by decide +kernel

def bundle34 : List Ticket :=
  [⟨304469,[2,31],false⟩,
   ⟨305301,[30,10,32],false⟩,
   ⟨305317,[38],false⟩,
   ⟨305321,[11,3],false⟩,
   ⟨305429,[7,19],false⟩,
   ⟨305445,[42,19],false⟩,
   ⟨305477,[38],false⟩,
   ⟨305493,[31],false⟩]

lemma bundle34_ok : bundle34.all (fun a => a.passed rating) := by decide +kernel

def bundle35 : List Ticket :=
  [⟨305733,[6,5,16],false⟩,
   ⟨305749,[6,42,31],false⟩,
   ⟨305813,[9],false⟩,
   ⟨305829,[38],false⟩,
   ⟨305833,[3,11],false⟩,
   ⟨332885,[16],false⟩,
   ⟨332949,[27,2],false⟩,
   ⟨332965,[0],false⟩]

lemma bundle35_ok : bundle35.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
