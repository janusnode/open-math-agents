import LiftReduction
import Frame0
import Frame102
import Frame121
import Frame122
import Frame126
import Frame140
import Frame4
import Frame27
import Frame29
import Frame36
import Frame61
import Frame65
import Frame67
import Frame69
import Frame72
import Frame76
import Frame87
import Frame97
import Frame106
import Frame111
import Frame114
import Frame118
import Frame124
import Frame147
import Frame153
import Frame156
import Frame160
import Frame167
import Frame170
import Frame173
import Frame175
/-!
# Certified word coverage for the coupled action on oriented edges

The uniform frame rules depend on a single twist bit. Each word on
the output list of the finite reduction has a checked certificate.
-/
open SimpleGraph
namespace Twenty.Framed.Check
open Ports

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem coverage (t : Bool) : All t (survivors t) := by
  cases t
  · exact (cons done0
      (cons done4
      (cons done17
      (cons done27
      (cons done28
      (cons done29
      (cons done32
      (cons done36
      (cons done44
      (cons done61
      (cons done62
      (cons done65
      (cons done66
      (cons done67
      (cons done68
      (cons done69
      (cons done71
      (cons done72
      (cons done75
      (cons done76
      (cons done80
      (cons done87
      (cons done94
      (cons done97
      (cons done100
      (cons done102
      (cons done106
      (cons done109
      (cons done111
      (cons done112
      (cons done114
      (cons done115
      (cons done118
      (cons done121
      (cons done122
      (cons done123
      (cons done124
      (cons done125
      (nil false)))))))))))))))))))))))))))))))))))))))
  · exact (cons done126
      (cons done140
      (cons done147
      (cons done151
      (cons done153
      (cons done154
      (cons done156
      (cons done157
      (cons done160
      (cons done162
      (cons done167
      (cons done169
      (cons done170
      (cons done171
      (cons done173
      (cons done174
      (cons done175
      (nil true))))))))))))))))))

theorem coupled {V : Type} {G : SimpleGraph V} {M : V → V}
    [Fintype V] [DecidableRel G.Adj] (S : Action G M) (C : Coupled G M)
    (a : (cycleGraph 20).Copy G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬cycleGraph (2*m+1) ⊑ G)
    (no : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G) : Labels.Tiling G := by
  apply coupled_reduction S C (no 5 (by decide)) a
  intro F t f R π x U deny w mem hw
  exact resolve U x S.hg odd no deny (coverage t w mem) hw

end Twenty.Framed.Check
#print axioms Twenty.Framed.Check.coupled
