import FullTurnThetaTwoComposition
import R8LocalClosure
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
theorem all_raw_checked_local_closures {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G) :
    ∀ i : Fin 22, ClosesTargets G (rawNextTargets i) →
      ¬ (natEdgeGraph (rawCatalogue i).vertexCount (rawCatalogue i).edges) ⊑ G := by
  intro i
  fin_cases i
  · exact closure_of_local_transition rawPatch0.target.vertexCount rawPatch0.target.edges raw0NextTargets (raw0_transition avoid cover)
  · exact closure_of_local_transition rawPatch1.target.vertexCount rawPatch1.target.edges raw1NextTargets (raw1_transition avoid cover)
  · exact closure_of_local_transition rawPatch2.target.vertexCount rawPatch2.target.edges raw2NextTargets (raw2_transition avoid cover)
  · exact closure_of_local_transition rawPatch3.target.vertexCount rawPatch3.target.edges raw3NextTargets (raw3_transition avoid cover)
  · exact closure_of_local_transition rawPatch4.target.vertexCount rawPatch4.target.edges raw4NextTargets (raw4_transition avoid cover)
  · exact closure_of_local_transition rawPatch5.target.vertexCount rawPatch5.target.edges raw5NextTargets (raw5_transition avoid cover)
  · exact closure_of_local_transition rawPatch6.target.vertexCount rawPatch6.target.edges raw6NextTargets (raw6_transition avoid cover)
  · exact closure_of_local_transition rawPatch7.target.vertexCount rawPatch7.target.edges raw7NextTargets (raw7_transition avoid cover)
  · exact closure_of_local_transition rawPatch8.target.vertexCount rawPatch8.target.edges raw8NextTargets (raw8_transition avoid cover)
  · exact closure_of_local_transition rawPatch9.target.vertexCount rawPatch9.target.edges raw9NextTargets (raw9_transition avoid cover)
  · exact closure_of_local_transition rawPatch10.target.vertexCount rawPatch10.target.edges raw10NextTargets (raw10_transition avoid cover)
  · exact closure_of_local_transition rawPatch11.target.vertexCount rawPatch11.target.edges raw11NextTargets (raw11_transition avoid cover)
  · exact closure_of_local_transition rawPatch12.target.vertexCount rawPatch12.target.edges raw12NextTargets (raw12_transition avoid cover)
  · exact closure_of_local_transition rawPatch13.target.vertexCount rawPatch13.target.edges raw13NextTargets (raw13_transition avoid cover)
  · exact closure_of_local_transition rawPatch14.target.vertexCount rawPatch14.target.edges raw14NextTargets (raw14_transition avoid cover)
  · exact closure_of_local_transition rawPatch15.target.vertexCount rawPatch15.target.edges raw15NextTargets (raw15_transition avoid cover)
  · exact closure_of_local_transition rawPatch16.target.vertexCount rawPatch16.target.edges raw16NextTargets (raw16_transition avoid cover)
  · exact closure_of_local_transition rawPatch17.target.vertexCount rawPatch17.target.edges raw17NextTargets (raw17_transition avoid cover)
  · exact closure_of_local_transition rawPatch18.target.vertexCount rawPatch18.target.edges raw18NextTargets (raw18_transition avoid cover)
  · exact closure_of_local_transition rawPatch19.target.vertexCount rawPatch19.target.edges raw19NextTargets (raw19_transition avoid cover)
  · exact closure_of_local_transition rawPatch20.target.vertexCount rawPatch20.target.edges raw20NextTargets (raw20_transition avoid cover)
  · exact closure_of_local_transition rawPatch21.target.vertexCount rawPatch21.target.edges raw21NextTargets (raw21_transition avoid cover)
end FullTurnCertificate
