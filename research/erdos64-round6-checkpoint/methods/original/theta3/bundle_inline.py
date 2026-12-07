"""Make one reduction-compatible lemma with all auxiliary data local.

Reuse the already checked local CI/FO/DT conversion from round5, and the
already checked NF/TC conversion from round6 theta2.  New geometric and
matching declarations are renamed and localized mechanically below.
"""
from pathlib import Path
import hashlib, json, re

here = Path(__file__).resolve().parent
repo = here.parents[2]
old = repo / '.oma/erdos64-round5/overlap'
theta2 = here.parent / 'theta2'
base = (old / 'ThetaInline.lean').read_text()
start = base.index(' := by\n', base.index('theorem theta_extract')) + len(' := by\n')
finish = base.rindex('  exact DT_theta_data_of_forbidden_not_unique_two')
base_body = base[start:finish]
two = (theta2 / 'ThetaTwoInline.lean').read_text()
start = two.index('  have NF_step_adj')
finish = two.index('  /- A clean theta2 gives all neighbor-pair types everywhere.')
two_body = two[start:finish]

name_sources = [
    ('CubicDodecagonIntersection', old/'CubicDodecagonIntersection.lean', 'CI_'),
    ('FourOverlapCycle16', old/'FourOverlapCycle16.lean', 'FO_'),
    ('DodecagonTheta', old/'DodecagonTheta.lean', 'DT_'),
    ('ThetaSixNoFourth', old/'ThetaSixNoFourth.lean', 'NF_'),
    ('ThetaTwoCoverage', theta2/'ThetaTwoCoverage.lean', 'TC_'),
]
mods = [
    ('DodecagonArcs', repo/'.oma/erdos64-round4/girth12-q2/DodecagonArcs.lean', 'DA_', []),
    ('ShortDetourCycle', repo/'.oma/erdos64-round4/girth12-q2/ShortDetourCycle.lean', 'SD_', []),
    ('DodecagonSupport', repo/'.oma/erdos64-round4/girth12-q2/DodecagonSupport.lean', 'DS_', []),
    ('CleanDodecagonChain', repo/'.oma/erdos64-round4/girth12-q2/CleanDodecagonChain.lean', 'CC_', []),
    ('ThetaThreeMatching', here/'ThetaThreeMatching.lean', 'TM_', []),
    ('ThetaThreeGeometry', here/'ThetaThreeGeometry.lean', 'TG_', ['ThetaThreeMatching']),
    ('ThetaThreeSelection', here/'ThetaThreeSelection.lean', 'TS_', ['ThetaThreeMatching','ThetaThreeGeometry']),
    ('ThetaThreeUncovered', here/'ThetaThreeUncovered.lean', 'TU_', ['ThetaThreeMatching','ThetaThreeGeometry','ThetaThreeSelection']),
]
names = {}
declaration = r'^(?:@\[[^\n]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?(?:abbrev|def|lemma|theorem)\s+(\w+)'
for ns, path, prefix in name_sources + [(ns,path,prefix) for ns,path,prefix,_ in mods]:
    names[ns] = {name:prefix+name for name in re.findall(declaration,path.read_text(),re.M)}

parts = [base_body, two_body]
for ns, path, prefix, opened in mods:
    src = path.read_text()
    src = '\n'.join(line for line in src.splitlines() if not line.startswith(
        ('import ','namespace ','open ','end '+ns,'#print ')))
    for other, declarations in names.items():
        for name, new in sorted(declarations.items(), key=lambda x:-len(x[0])):
            src = src.replace(other+'.'+name,new)
    unqualified = {}
    for other in opened+[ns]:
        unqualified.update(names[other])
    for name,new in sorted(unqualified.items(), key=lambda x:-len(x[0])):
        src = re.sub(r'(?<![\w.])'+re.escape(name)+r'\b',new,src)
    src = re.sub(r'^@\[[^\n]*\]\s*','',src,flags=re.M)
    src = re.sub(r'^(?:private\s+)?(?:lemma|theorem)\s+','have ',src,flags=re.M)
    src = re.sub(r'^(?:private\s+)?(?:noncomputable\s+)?def\s+(\w*forward)\b','let rec \\1',src,flags=re.M)
    src = re.sub(r'^(?:private\s+)?(?:noncomputable\s+)?(?:def|abbrev)\s+','let ',src,flags=re.M)
    src = src.replace('Type*','Type').replace('/--','/-').replace('/-!','/-').replace('push_neg','push Not')
    if ns == 'DodecagonArcs':
        src = src.replace('by simpa using hf','by simpa [DA_forward_length] using hf').replace('by simpa using hr','by simpa [DA_forward_length] using hr')
        begin = src.index('let rec DA_forward')
        end = src.index('\n\nhave DA_forward_length',begin)
        src = src[:begin]+'''let DA_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
  Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
    (Walk.nil.copy rfl (by simp))
    (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
      (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))'''+src[end:]
    if ns == 'CleanDodecagonChain':
        src = src.replace('let CC_Region :=', 'let CC_Region : Type :=')
    parts.append('\n'.join('  '+line if line else '' for line in src.splitlines()))

head = '''import Mathlib

namespace ThetaThreeInline
open SimpleGraph Function
open Fin.NatCast

/- All auxiliary definitions and any finite data are local to this lemma. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
lemma theta_three_missing_data {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v∈Set.range c ∧ v∈Set.range d ∧ v∈Set.range e ∧
      Set.range c≠Set.range d ∧ Set.range c≠Set.range e ∧ Set.range d≠Set.range e)
    (htheta : ∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤3) ∧
      (∀ i : Fin 12, i.val≤3 → a i=b i))
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u≠w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w) :
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → a i=b i)) ∨ cycleGraph 32 ⊑ G := by
  classical
'''
tail = '''
  have girth : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length :=
    TU_cycle_length_ge_twelve hbip h4 h6 h8 h10
  have bad : ∃ v, ¬TC_TurnSupport G v := by
    by_contra hn
    have full : ∀ v, TC_TurnSupport G v := by
      intro v
      by_contra hv
      exact hn ⟨v,hv⟩
    apply hmissing
    intro u v w huv hvw huw
    obtain ⟨C,hv,hu,hw⟩ := full v u w huv.symm hvw huw
    obtain ⟨D,h0,h1,h2,_⟩ := TC_align_two_path girth C huv hvw huw hu hv hw
    exact ⟨D,h0,h1,h2⟩
  exact TU_theta_three_missing_forces_five_or_cycle32_forbidden
    G hdeg hvt hbip h4 h6 h8 h10 htriple htheta bad

#print axioms theta_three_missing_data
end ThetaThreeInline
'''
out = here/'ThetaThreeInline.lean'
out.write_text(head+'\n'.join(parts)+tail)
manifest = {'bundle':out.name, 'bytes':out.stat().st_size, 'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),
            'bases':[{'path':str(p.relative_to(repo)), 'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in [old/'ThetaInline.lean',theta2/'ThetaTwoInline.lean']],
            'modules':[{'path':str(p.relative_to(repo)),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for _,p,_,_ in mods]}
here.joinpath('INLINE-BUNDLE-MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:v for k,v in manifest.items() if k not in ['bases','modules']}))
