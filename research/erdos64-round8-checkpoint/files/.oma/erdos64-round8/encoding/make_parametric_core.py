from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
text=(HERE/'PackedWordHybrid.lean').read_text()
text=text.replace('import WordFoldCore\n','')
text=text.replace('refinementEvidence_of_wordEnumeration','refinementEvidence_of_foldEnumeration')
text=text.replace('(edges : List (ℕ×ℕ)) (targets : List NextTarget) (pool : List (List ℕ))\n    (prune', '''(edges : List (ℕ×ℕ)) (targets : List NextTarget)
    (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (hleaf : ∀state input rest,leaf state input=some rest →
      LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets)
    (prune''')
text=text.replace('(wordFoldLeaf pool targets edges)','leaf')
text=text.replace('(fun _ _ _ h => wordFoldLeaf_sound h)','hleaf')
text=text.replace('  pool : List (List ℕ)\n  prune', '''  leaf : PartialState (Fin n) → List ℕ → Option (List ℕ)
  leaf_sound : ∀state input rest,leaf state input=some rest →
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets
  prune''')
text=text.replace('(wordFoldLeaf ctx.stage.pool ctx.stage.targets ctx.stage.edges)','ctx.stage.leaf')
text=text.replace('ctx.stage.edges ctx.stage.targets ctx.stage.pool\n    ctx.stage.prune', 'ctx.stage.edges ctx.stage.targets ctx.stage.leaf ctx.stage.leaf_sound\n    ctx.stage.prune')
text=text.replace('unpackIds','unpackJobIds')
marker='open SimpleGraph Function\n'
extra='''
def unpackJobIds : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | count+1,bits,word => word%(2^bits)::unpackJobIds count bits (word.shiftRight bits)

def runHybridFold {n : ℕ} (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : List ℕ) :=
  foldEnumeration leaf prune S m faces input

theorem runHybridFold_eq {n : ℕ} (leaf : PartialState (Fin n) → List ℕ → Option (List ℕ))
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : List ℕ) :
    runHybridFold leaf prune S m faces input=foldEnumeration leaf prune S m faces input := rfl
'''
text=text.replace(marker,marker+extra)
text=text.replace('jobs.all fun job => decide (foldEnumeration\n    ctx.stage.leaf','jobs.all fun job => decide (runHybridFold\n    ctx.stage.leaf')
text=text.replace('(of_decide_eq_true ((List.all_eq_true.mp checked) job hjob))','(by simpa only [runHybridFold_eq] using\n      of_decide_eq_true ((List.all_eq_true.mp checked) job hjob))')
assert 'wordFoldLeaf'not in text and 'stage.pool'not in text and 'PooledSixCore'not in text
target=HERE/'PackedHybridCore.lean';target.write_text(text)
rec={'source':target.name,'bytes':target.stat().st_size,'sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'imports':['FullTurnHybridRefinement'],'status':'UNTRUSTED until strict receipt','API':'HybridStage fields edges,targets,leaf,leaf_sound,prune,bits. runHybridFold + runHybridFold_eq form the single replacement point for a proved normalization-equivalent enumerator.'}
(HERE/'PARAMETRIC-CORE-GENERATION.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec))
