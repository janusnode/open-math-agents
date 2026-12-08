import CachedWordCore
import NeighborEdgeCache
namespace FullTurnCertificate
open SimpleGraph
def lightRankLeaf {n : ℕ} (data : RankBundle) (pool : List (List ℕ))
    (targets : List NextTarget) (edges : List (ℕ×ℕ))
    (state : PartialState (Fin n)) : List ℕ → Option (List ℕ) :=
  let labels := cycleLabel state.2
  let adj := extensionAdj (rankBundleAdj n data) labels
  packedLeaf (fun w => (requiredEdges w).all (fun e => adj e.1 e.2))
    pool targets (extensionEdges edges labels)
theorem lightRankLeaf_sound {n : ℕ} {data : RankBundle} {pool : List (List ℕ)}
    {targets : List NextTarget} {edges : List (ℕ×ℕ)} {state : PartialState (Fin n)}
    {input rest : List ℕ} (hv : RankBundleValid n edges data)
    (hp : checkCachedPool pool=true)
    (h : lightRankLeaf data pool targets edges state input=some rest) :
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets := by
  apply packedLeaf_sound_of_lookup (h:=h)
  intro index word w hw hparse he
  have hc := (cachedWord_sound hparse (cachedPool_word hp hw)).2
  apply WitnessValid_of_requiredEdges hc
  intro e hem
  exact extensionAdj_sound (fun _ _ hAdj => rankBundleAdj_sound hv hAdj)
    (cycleLabel state.2) ((List.all_eq_true.mp he) e hem)
theorem rawPatch_transition_of_rankLight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (p : RawPatchData) (hp : PatchPositive p)
    (data : RankBundle) (hv : RankBundleValid p.target.vertexCount p.target.edges data)
    (targets : List NextTarget) (pool : List (List ℕ)) (ids : List ℕ)
    (hpool : checkCachedPool pool=true)
    (checked : foldEnumeration (lightRankLeaf data pool targets p.target.edges)
      (literalArcPrune (packedRanks data.ranks)) (assignmentSupport (patchRootAssignment p hp))
      (patchRootAssignment p hp) (patchFaceFunctions p hp) ids=some [])
    (f : (natEdgeGraph p.target.vertexCount p.target.edges).Copy G) :
    ∃index : ℕ,∃target : NextTarget,targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_literalArcFolded avoid cover p hp (rankBundleOracle data)
    (packedRanks data.ranks) (rankBundle_oracle_valid hv) (rankBundle_length_summary hv)
    targets (lightRankLeaf data pool targets p.target.edges)
    (fun _ _ _ h => lightRankLeaf_sound hv hpool h) ids [] checked f
#print axioms lightRankLeaf_sound
#print axioms rawPatch_transition_of_rankLight
end FullTurnCertificate
