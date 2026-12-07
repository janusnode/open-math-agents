import FullTurnThetaTwoComposition
import Raw0Transition
import Raw1Transition
import Raw2Transition
import Raw3Transition
import Raw4Transition
import Raw5Transition
import Raw6Transition
import Raw7Transition
import Raw8Transition
import Raw9Transition
import Raw10Transition
import Raw11Transition
import Raw12Transition
import Raw13Transition
import Raw14Transition
import Raw15Transition
import Raw16Transition
import Raw17Transition
import Raw18Transition
import Raw19Transition
import Raw20Transition
import Raw21Transition

namespace FullTurnCertificate
open SimpleGraph

theorem raw0_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 0)) :
    ¬ (natEdgeGraph (rawCatalogue 0).vertexCount (rawCatalogue 0).edges) ⊑ G := by
  change ClosesTargets G raw0NextTargets at closed
  change ¬ (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw0_transition avoid cover f
  exact closed index target ht hcopy

theorem raw1_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 1)) :
    ¬ (natEdgeGraph (rawCatalogue 1).vertexCount (rawCatalogue 1).edges) ⊑ G := by
  change ClosesTargets G raw1NextTargets at closed
  change ¬ (natEdgeGraph rawPatch1.target.vertexCount rawPatch1.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw1_transition avoid cover f
  exact closed index target ht hcopy

theorem raw2_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 2)) :
    ¬ (natEdgeGraph (rawCatalogue 2).vertexCount (rawCatalogue 2).edges) ⊑ G := by
  change ClosesTargets G raw2NextTargets at closed
  change ¬ (natEdgeGraph rawPatch2.target.vertexCount rawPatch2.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw2_transition avoid cover f
  exact closed index target ht hcopy

theorem raw3_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 3)) :
    ¬ (natEdgeGraph (rawCatalogue 3).vertexCount (rawCatalogue 3).edges) ⊑ G := by
  change ClosesTargets G raw3NextTargets at closed
  change ¬ (natEdgeGraph rawPatch3.target.vertexCount rawPatch3.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw3_transition avoid cover f
  exact closed index target ht hcopy

theorem raw4_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 4)) :
    ¬ (natEdgeGraph (rawCatalogue 4).vertexCount (rawCatalogue 4).edges) ⊑ G := by
  change ClosesTargets G raw4NextTargets at closed
  change ¬ (natEdgeGraph rawPatch4.target.vertexCount rawPatch4.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw4_transition avoid cover f
  exact closed index target ht hcopy

theorem raw5_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 5)) :
    ¬ (natEdgeGraph (rawCatalogue 5).vertexCount (rawCatalogue 5).edges) ⊑ G := by
  change ClosesTargets G raw5NextTargets at closed
  change ¬ (natEdgeGraph rawPatch5.target.vertexCount rawPatch5.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw5_transition avoid cover f
  exact closed index target ht hcopy

theorem raw6_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 6)) :
    ¬ (natEdgeGraph (rawCatalogue 6).vertexCount (rawCatalogue 6).edges) ⊑ G := by
  change ClosesTargets G raw6NextTargets at closed
  change ¬ (natEdgeGraph rawPatch6.target.vertexCount rawPatch6.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw6_transition avoid cover f
  exact closed index target ht hcopy

theorem raw7_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 7)) :
    ¬ (natEdgeGraph (rawCatalogue 7).vertexCount (rawCatalogue 7).edges) ⊑ G := by
  change ClosesTargets G raw7NextTargets at closed
  change ¬ (natEdgeGraph rawPatch7.target.vertexCount rawPatch7.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw7_transition avoid cover f
  exact closed index target ht hcopy

theorem raw8_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 8)) :
    ¬ (natEdgeGraph (rawCatalogue 8).vertexCount (rawCatalogue 8).edges) ⊑ G := by
  change ClosesTargets G raw8NextTargets at closed
  change ¬ (natEdgeGraph rawPatch8.target.vertexCount rawPatch8.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw8_transition avoid cover f
  exact closed index target ht hcopy

theorem raw9_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 9)) :
    ¬ (natEdgeGraph (rawCatalogue 9).vertexCount (rawCatalogue 9).edges) ⊑ G := by
  change ClosesTargets G raw9NextTargets at closed
  change ¬ (natEdgeGraph rawPatch9.target.vertexCount rawPatch9.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw9_transition avoid cover f
  exact closed index target ht hcopy

theorem raw10_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 10)) :
    ¬ (natEdgeGraph (rawCatalogue 10).vertexCount (rawCatalogue 10).edges) ⊑ G := by
  change ClosesTargets G raw10NextTargets at closed
  change ¬ (natEdgeGraph rawPatch10.target.vertexCount rawPatch10.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw10_transition avoid cover f
  exact closed index target ht hcopy

theorem raw11_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 11)) :
    ¬ (natEdgeGraph (rawCatalogue 11).vertexCount (rawCatalogue 11).edges) ⊑ G := by
  change ClosesTargets G raw11NextTargets at closed
  change ¬ (natEdgeGraph rawPatch11.target.vertexCount rawPatch11.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw11_transition avoid cover f
  exact closed index target ht hcopy

theorem raw12_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 12)) :
    ¬ (natEdgeGraph (rawCatalogue 12).vertexCount (rawCatalogue 12).edges) ⊑ G := by
  change ClosesTargets G raw12NextTargets at closed
  change ¬ (natEdgeGraph rawPatch12.target.vertexCount rawPatch12.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw12_transition avoid cover f
  exact closed index target ht hcopy

theorem raw13_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 13)) :
    ¬ (natEdgeGraph (rawCatalogue 13).vertexCount (rawCatalogue 13).edges) ⊑ G := by
  change ClosesTargets G raw13NextTargets at closed
  change ¬ (natEdgeGraph rawPatch13.target.vertexCount rawPatch13.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw13_transition avoid cover f
  exact closed index target ht hcopy

theorem raw14_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 14)) :
    ¬ (natEdgeGraph (rawCatalogue 14).vertexCount (rawCatalogue 14).edges) ⊑ G := by
  change ClosesTargets G raw14NextTargets at closed
  change ¬ (natEdgeGraph rawPatch14.target.vertexCount rawPatch14.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw14_transition avoid cover f
  exact closed index target ht hcopy

theorem raw15_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 15)) :
    ¬ (natEdgeGraph (rawCatalogue 15).vertexCount (rawCatalogue 15).edges) ⊑ G := by
  change ClosesTargets G raw15NextTargets at closed
  change ¬ (natEdgeGraph rawPatch15.target.vertexCount rawPatch15.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw15_transition avoid cover f
  exact closed index target ht hcopy

theorem raw16_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 16)) :
    ¬ (natEdgeGraph (rawCatalogue 16).vertexCount (rawCatalogue 16).edges) ⊑ G := by
  change ClosesTargets G raw16NextTargets at closed
  change ¬ (natEdgeGraph rawPatch16.target.vertexCount rawPatch16.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw16_transition avoid cover f
  exact closed index target ht hcopy

theorem raw17_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 17)) :
    ¬ (natEdgeGraph (rawCatalogue 17).vertexCount (rawCatalogue 17).edges) ⊑ G := by
  change ClosesTargets G raw17NextTargets at closed
  change ¬ (natEdgeGraph rawPatch17.target.vertexCount rawPatch17.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw17_transition avoid cover f
  exact closed index target ht hcopy

theorem raw18_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 18)) :
    ¬ (natEdgeGraph (rawCatalogue 18).vertexCount (rawCatalogue 18).edges) ⊑ G := by
  change ClosesTargets G raw18NextTargets at closed
  change ¬ (natEdgeGraph rawPatch18.target.vertexCount rawPatch18.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw18_transition avoid cover f
  exact closed index target ht hcopy

theorem raw19_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 19)) :
    ¬ (natEdgeGraph (rawCatalogue 19).vertexCount (rawCatalogue 19).edges) ⊑ G := by
  change ClosesTargets G raw19NextTargets at closed
  change ¬ (natEdgeGraph rawPatch19.target.vertexCount rawPatch19.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw19_transition avoid cover f
  exact closed index target ht hcopy

theorem raw20_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 20)) :
    ¬ (natEdgeGraph (rawCatalogue 20).vertexCount (rawCatalogue 20).edges) ⊑ G := by
  change ClosesTargets G raw20NextTargets at closed
  change ¬ (natEdgeGraph rawPatch20.target.vertexCount rawPatch20.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw20_transition avoid cover f
  exact closed index target ht hcopy

theorem raw21_checked_local_closure {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (closed : ClosesTargets G (rawNextTargets 21)) :
    ¬ (natEdgeGraph (rawCatalogue 21).vertexCount (rawCatalogue 21).edges) ⊑ G := by
  change ClosesTargets G raw21NextTargets at closed
  change ¬ (natEdgeGraph rawPatch21.target.vertexCount rawPatch21.target.edges) ⊑ G
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := raw21_transition avoid cover f
  exact closed index target ht hcopy

theorem all_raw_checked_local_closures {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G) :
    ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G := by
  intro i
  fin_cases i
  · exact raw0_checked_local_closure avoid cover
  · exact raw1_checked_local_closure avoid cover
  · exact raw2_checked_local_closure avoid cover
  · exact raw3_checked_local_closure avoid cover
  · exact raw4_checked_local_closure avoid cover
  · exact raw5_checked_local_closure avoid cover
  · exact raw6_checked_local_closure avoid cover
  · exact raw7_checked_local_closure avoid cover
  · exact raw8_checked_local_closure avoid cover
  · exact raw9_checked_local_closure avoid cover
  · exact raw10_checked_local_closure avoid cover
  · exact raw11_checked_local_closure avoid cover
  · exact raw12_checked_local_closure avoid cover
  · exact raw13_checked_local_closure avoid cover
  · exact raw14_checked_local_closure avoid cover
  · exact raw15_checked_local_closure avoid cover
  · exact raw16_checked_local_closure avoid cover
  · exact raw17_checked_local_closure avoid cover
  · exact raw18_checked_local_closure avoid cover
  · exact raw19_checked_local_closure avoid cover
  · exact raw20_checked_local_closure avoid cover
  · exact raw21_checked_local_closure avoid cover

#print axioms all_raw_checked_local_closures
end FullTurnCertificate
