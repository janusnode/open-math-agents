import ArcPruneLiteral
import NormalizedArcPrune
import PackedInputs0
import GenericPooledWitness
import FastCycle
import EdgeBitCache
namespace FullTurnCertificate
open SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def fastBenchPooledLeaf (pool : List (List ℕ)) (targets : List NextTarget)
    (edges : List (ℕ×ℕ)) : List ℕ → Option (List ℕ)
  | [] => none
  | index::ids => do
    let word ← lookupPooledWord pool index
    let code ← decodePooledAscii word
    let rest ← fastCheckLeaf (bitAdj (graphBits edges)) targets edges code
    if rest=[] then some ids else none

theorem fastBenchPooledLeaf_sound {pool : List (List ℕ)} {targets : List NextTarget}
    {edges : List (ℕ×ℕ)} {input output : List ℕ}
    (h : fastBenchPooledLeaf pool targets edges input=some output) : LeafEvidence edges targets := by
  cases input with
  | nil => simp [fastBenchPooledLeaf] at h
  | cons index ids =>
    cases hw : lookupPooledWord pool index with
    | none => simp [fastBenchPooledLeaf,hw] at h
    | some word =>
      cases hd : decodePooledAscii word with
      | none => simp [fastBenchPooledLeaf,hw,hd] at h
      | some code =>
        cases hc : fastCheckLeaf (bitAdj (graphBits edges)) targets edges code with
        | none => simp [fastBenchPooledLeaf,hw,hd,hc] at h
        | some rest => exact fastCheckLeaf_sound (fun _ _ h => bitAdj_sound h) hc

def arcBenchPooledLeaf {n : ℕ} (pool : List (List ℕ)) (targets : List NextTarget)
    (edges : List (ℕ×ℕ)) (state : PartialState (Fin n)) :
    List ℕ → Option (List ℕ) :=
  fastBenchPooledLeaf pool targets (extensionEdges edges (cycleLabel state.2))
def raw0NextTargets : List NextTarget := [rawPatch8.target,rawPatch9.target,rawPatch10.target,rawPatch11.target,rawPatch12.target,rawPatch13.target]
def raw0PooledWords : List (List ℕ) := [[0x1fe2426106a6e,0x1fe1c764cf161b56746795264478d16243,0x1fe1c766d1ab66ee1cc185536ecb36b0e2,0x1fe1c764cf161b5a746795264478d16243,0x1fea3566c98b08505cb86ed9ab466c98b085076ecb36b0e2,0x1fe1c764cda356cddc3983b766b8d16243,0x1fe1c764cda356da746795264478d16243,0x1fe1c766d1ab66ee1cc185536ecd76b0e2,0x1fe1c766d1ab66ee1cc1dbb35d8b36b0e2,0x1fe1c7993674fa146953a9b766bb15eb55,0x1fe1d760c593368d5b3770e60c2a94e951a13e74d9956b57b166d69d19f34b,0x1fe1d760c5933c586d59b15eb55993674fa146953a90a0b970ddb69d19f34b,0x1fe1d760c5933c586d59b15eb55993674fa146953a90a0edd9af569d19e54b,0x1fe1d760c5933c586d59b15eb55993674fa146953a90a0edd9af569d19f34b,0x1fe1d760c6655ad5ec59b587133650e2458d1e449952f367d1a6851a54ea42,0x1fe1d760c6655ad5ec59b587133650e2458d1e449952f367d1a756bd9b6a42],[0xff3983062c99b46ad9bb873061438916347912654b993674fa146953a956b57b166d61c59f469d5af66d,0x1fea3360c593368d5b3770e60c260c5933c586d59d19f34b,0x1fea3362c25ca93223c68b121b262c25cacfa34d09f3a6cc,0x1fea3364c584282e5c376cd5a3364c5842a9b766b8d16243]]
def raw0PooledIds : List ℕ := [0,0,0,0,0,15,9,7,2,2,14,0,0,0,0,0,16,1,1,3,2,18,0,19,13,8,17,10,4,12,1,1,3,4,5,11,6]
theorem raw0_direct_normalized_checked :
    foldEnumeration (arcBenchPooledLeaf raw0PooledWords raw0NextTargets rawPatch0.target.edges)
      (normalizedDigitsPrune (by decide) raw0CompactLengthOracle)
      (assignmentSupport (patchRootAssignment rawPatch0 rawPatch0_positive))
      (patchRootAssignment rawPatch0 rawPatch0_positive)
      (patchFaceFunctions rawPatch0 rawPatch0_positive) raw0PooledIds=some [] := by
  decide +kernel

theorem raw0_direct_normalized_transition {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsWitnesses G) (cover : FullTurnCoverage G)
    (f : (natEdgeGraph rawPatch0.target.vertexCount rawPatch0.target.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), raw0NextTargets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  rawPatch_transition_of_literalArcFolded avoid cover rawPatch0 rawPatch0_positive
    raw0FastOracle raw0CompactLengthOracle raw0_fast_oracle_valid raw0_compact_length_summary
    raw0NextTargets (arcBenchPooledLeaf raw0PooledWords raw0NextTargets rawPatch0.target.edges)
    (fun _ _ _ h => fastBenchPooledLeaf_sound h) raw0PooledIds [] (by simpa only [normalizedDigitsPrune,normalizeAssignmentDigits_eq,literalArcPrune] using raw0_direct_normalized_checked) f
#print axioms raw0_direct_normalized_checked
#print axioms raw0_direct_normalized_transition
end FullTurnCertificate
