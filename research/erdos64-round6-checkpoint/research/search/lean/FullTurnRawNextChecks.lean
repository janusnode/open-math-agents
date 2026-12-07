import FullTurnRawCatalog

/-! Every intermediate N leaf is checked against its actual source extension
and canonical dense next patch. This does not assume enumeration completeness. -/

namespace FullTurnCertificate
open SimpleGraph

structure RawNextCase where
  source : RawPatchData
  key : String
  targetIndex : ℕ
  code : String

def RawNextChecked (c : RawNextCase) : Prop :=
  checkNext rawTargets (patchExtensionEdges c.source c.key.toList) c.code.toList =
    some (c.targetIndex,[])

instance (c : RawNextCase) : Decidable (RawNextChecked c) := by
  unfold RawNextChecked
  infer_instance

def rawNextCases : List RawNextCase := [
  ⟨rawPatch0,"B0KJ.......T",8,"N80123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabghijklm"⟩,
  ⟨rawPatch1,"B0KJ.......A",9,"N90123456789ABCDEFGHIJKLMNOPQRSTUVWXYZafghijkl"⟩,
  ⟨rawPatch3,"B0K........A",10,"NA0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZaefghijkl"⟩,
  ⟨rawPatch5,"B0KJ........",11,"NB0123456789ABCDEFGHIJKLMNOPUVWXYZab"⟩,
  ⟨rawPatch5,"B0KJ.......A",12,"NC0123456789ABCDEFGHIJKLMNOPUVWXYZa"⟩,
  ⟨rawPatch7,"B0KJ.......A",13,"ND0123456789ABCDEFGHIJKLMNOPQRSTYZabcde"⟩,
  ⟨rawPatch9,"32CD.......4",14,"NE0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghmnopqrs"⟩,
  ⟨rawPatch11,"32CD.......4",15,"NF0123456789ABCDEFGHIJKLMNOPQRSTUVWXcdefghi"⟩,
  ⟨rawPatch12,"32CD........",16,"NG0123456789ABCDEFGHIJKLMNOPQRSTUVWbcdefghi"⟩,
  ⟨rawPatch12,"32CD.......4",17,"NH0123456789ABCDEFGHIJKLMNOPQRSTUVWbcdefgh"⟩,
  ⟨rawPatch13,"32CD.......4",18,"NI0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZafghijkl"⟩,
  ⟨rawPatch15,"54ed.......6",19,"NJ0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdejklmnop"⟩,
  ⟨rawPatch16,"9AWV.......8",20,"NK0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdejklmnop"⟩,
  ⟨rawPatch18,"MLQR.......N",21,"NL0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghmnopqrs"⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rawNextCases_checked : ∀ c∈rawNextCases, RawNextChecked c := by decide

theorem rawNext_copy {V : Type*} {G : SimpleGraph V}
    (c : RawNextCase) (hc : c∈rawNextCases)
    (F : ℕ → V) (hF : Set.InjOn F (Vertices (patchExtensionEdges c.source c.key.toList)))
    (hadj : ∀ u v, (u,v)∈patchExtensionEdges c.source c.key.toList → G.Adj (F u) (F v))
    {target : NextTarget} (ht : rawTargets[c.targetIndex]?=some target) :
    Nonempty ((natEdgeGraph target.vertexCount target.edges).Copy G) :=
  target_copy_of_checked_next F hF hadj ht (rawNextCases_checked c hc)

#print axioms rawNextCases_checked
#print axioms rawNext_copy
end FullTurnCertificate
