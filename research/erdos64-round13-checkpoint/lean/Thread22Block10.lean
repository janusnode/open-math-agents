import Thread22Rank
namespace TwentyTwo.Thread

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

def bundle40 : List Ticket :=
  [⟨611669,[4],false⟩,
   ⟨676501,[0],false⟩,
   ⟨677205,[2,8],false⟩,
   ⟨693589,[0],false⟩,
   ⟨697685,[0],false⟩,
   ⟨698709,[132],true⟩]

lemma bundle40_ok : bundle40.all (fun a => a.passed rating) := by decide +kernel


end TwentyTwo.Thread
