import Thread22Tables
import Thread22Completeness
open SimpleGraph
namespace TwentyTwo.Thread
open Ports.Run
variable {V : Type} {G : SimpleGraph V} {M : V → V} [Fintype V] [DecidableRel G.Adj]

theorem canonical_live (S : Setting G M) (H : Hits G M) {w : Word} (hw : Live G M w) :
    Live G M (canonical w) ∧ (canonical w ∈ representatives ∨ canonical w = 1398101) :=
  canonCover S H scan_all hw

theorem covers (S : Setting G M) (H : Hits G M) (n : ¬Zig.Alternates G M) :
    ∃ w ∈ representatives, Live G M w := fullCover S H scan_all n

end TwentyTwo.Thread
#print axioms TwentyTwo.Thread.covers
#print axioms TwentyTwo.Thread.canonical_live
