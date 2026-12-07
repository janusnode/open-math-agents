"""Preserve every original premise; add coverage-or-theta5 and flatten the batch."""
from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent;OLD=R.parent/'erdos64-round5/submission'
ID='Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2';NAME='reductions/'+ID+'.lean'
old=(OLD/NAME).read_text();blocks=[]
inputs={'theta2/ThetaTwoInline.lean':'fff5e79a574658f5fa51fd924fe186aac032d5f5ecefdd2d7ed614ea84ccfb69',
        'theta3/ThetaTripleMissingInline.lean':'73aaaea57d12383167c73339c812219207a1016356e7b189f9cc291db6f5eb40'}
for name,wanted in inputs.items():
    raw=(R/name).read_text();assert hashlib.sha256(raw.encode()).hexdigest()==wanted
    blocks.append('\n'.join(l for l in raw.splitlines() if not l.startswith('import ') and not l.lstrip().startswith('#')))
new=old.replace('namespace OMA.','\n\n'.join(blocks)+'\n\nnamespace OMA.',1)
failure='''    (¬ ∀ c d : (cycleGraph 12).Copy G,
      c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →'''
normal='''
    ((∀ u v w, G.Adj u v → G.Adj v w → u≠w →
        ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=v ∧ C 2=w) ∨
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤5) ∧
        (∀ i : Fin 12, i.val≤5 → A i=B i)) →'''
assert new.count(failure)==1;new=new.replace(failure,failure+normal)
oldbranch='''      · exact hthree V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
          hcollar hoverlap heven hsize hpow hprime hinvol htriple hpath'''
branch='''      · have hfinish := hthree V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
          hcollar hoverlap heven hsize hpow hprime hinvol htriple hpath
        by_cases hall : ∀ u v w, G.Adj u v → G.Adj v w → u≠w →
            ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=v ∧ C 2=w
        · exact hfinish (Or.inl hall)
        · rcases ThetaTripleMissingInline.triple_missing_data G hdeg htrans hbip h4 h6 h8 h10
              htriple hall with hfive | hc32
          · exact hfinish (Or.inr hfive)
          · exact ⟨5,by decide,by simpa using hc32⟩'''
assert oldbranch in new;new=new.replace(oldbranch,branch)
new=new.replace('H3 retains every original parent premise and assumes three distinct supports\nthrough one vertex together with failure of that two-path uniqueness property.',
 '''H3 retains every original global premise, triple witness, and failure of
two-path uniqueness. Its new structural premise leaves full ordered two-path
C12 coverage or a clean five-edge overlap. A missing-coverage graph with a
triple instead forces theta5 or an actual C32; the latter closes it. Both
remaining regimes are open. The nested theta reduction is folded here so
all reductions depend only on already merged parents. The reusable theta2
lemma also proves full coverage and four distinct supports per vertex.''')
new=new.replace('/-- The original girth-twelve branch with a triple and repeated two-path overlap. -/',
 '/-- All original open-case premises, with the proved coverage-or-theta5 normal form. -/')
def hypotheses(s):
    out={}
    for h in range(1,5):
        a=s.index(f'def H{h} : Prop :=');m=re.search(r'(?m)^/--|^lemma |^theorem |^def H',s[a+4:]);out[h]=s[a:a+4+m.start()]
    return out
ob,nb=hypotheses(old),hypotheses(new)
for h in (1,2,4):assert ob[h]==nb[h]
assert nb[3].replace(normal,'')==ob[3] and new.count('def H')==4
sha=hashlib.sha256(new.encode()).hexdigest()
for directory in ('submission','client-snapshot'):
    p=R/directory/NAME;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(new)
(R/'submission/flat-reduction-source-manifest.json').write_text(json.dumps({NAME:sha},indent=2)+'\n')
p=R/'submission/check-source-manifest.json';m=json.loads(p.read_text());m[NAME]=sha;p.write_text(json.dumps(m,indent=2)+'\n')
(R/'submission/global-normal-form-preservation.json').write_text(json.dumps({'source_sha256':sha,
 'H1_H2_H4_byte_identical':True,'H3_all_original_premises_and_conclusion_byte_identical':True,
 'H3_only_addition':normal,'inline_sources':inputs,'removed_nested_candidate':'reductions/'+ID+'.H3.R1.lean'},indent=2)+'\n')
print(json.dumps({'candidate':NAME,'sha256':sha,'bytes':len(new.encode()),'H3_raw_chars':len(nb[3])},indent=2))
