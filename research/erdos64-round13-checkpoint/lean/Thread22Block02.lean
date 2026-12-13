import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle8 : List Ticket :=
  [⟨42149,[0,30],false⟩,
   ⟨42261,[0,8],false⟩,
   ⟨42325,[31],false⟩,
   ⟨43029,[4,1,9],false⟩,
   ⟨43157,[31,8],false⟩,
   ⟨43349,[31],false⟩,
   ⟨43605,[21,19],false⟩,
   ⟨66577,[21,1],false⟩]

lemma bundle8_ok : bundle8.all (fun a => a.passed rating) := by decide +kernel

def bundle9 : List Ticket :=
  [⟨66581,[0],false⟩,
   ⟨66629,[0],false⟩,
   ⟨66633,[21,7],false⟩,
   ⟨66641,[21,7],false⟩,
   ⟨66645,[0],false⟩,
   ⟨66697,[21,4],false⟩,
   ⟨66709,[0],false⟩,
   ⟨66725,[0],false⟩]

lemma bundle9_ok : bundle9.all (fun a => a.passed rating) := by decide +kernel

def bundle10 : List Ticket :=
  [⟨66729,[3],false⟩,
   ⟨66821,[0],false⟩,
   ⟨66837,[0],false⟩,
   ⟨66853,[0],false⟩,
   ⟨66901,[0],false⟩,
   ⟨69701,[30,38],false⟩,
   ⟨69705,[0,21,4],false⟩,
   ⟨69717,[0],false⟩]

lemma bundle10_ok : bundle10.all (fun a => a.passed rating) := by decide +kernel

def bundle11 : List Ticket :=
  [⟨69893,[0],false⟩,
   ⟨69905,[21,13],false⟩,
   ⟨69909,[0],false⟩,
   ⟨69925,[28,26,20],false⟩,
   ⟨69929,[29,19],false⟩,
   ⟨69957,[31],false⟩,
   ⟨69961,[31],false⟩,
   ⟨69969,[31],false⟩]

lemma bundle11_ok : bundle11.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
