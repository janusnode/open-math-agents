"""Separate broad triple-support bundles; preserve all theta3 artifacts."""
from pathlib import Path
import hashlib,json,re

here=Path(__file__).resolve().parent
repo=here.parents[2]
old=repo/'.oma/erdos64-round5/overlap'
source=here/'ThetaTripleMissing.lean'
raw=source.read_text()
public=(here/'ThetaThreePublic.lean').read_text().replace('push_neg','push Not')
public+='\n\n-- Source: ThetaTripleMissing.lean\n\n'+'\n'.join(
    line for line in raw.splitlines() if not line.startswith(('import ','#print ')))+'\n'
public_out=here/'ThetaTripleMissingPublic.lean'
public_out.write_text(public)

base=(here/'ThetaThreeInline.lean').read_text()
start=base.index(' := by\n',base.index('lemma theta_three_missing_data'))+len(' := by\n')
end=base.index('\n  have girth :',start)
body=base[start:end]
head=base[:start].replace('namespace ThetaThreeInline','namespace ThetaTripleMissingInline').replace(
    'lemma theta_three_missing_data','lemma triple_missing_data')
begin_theta=head.index('    (htheta :')
end_theta=head.index('    (hmissing :',begin_theta)
head=head[:begin_theta]+head[end_theta:]
name_sources=[
 ('CubicDodecagonIntersection',old/'CubicDodecagonIntersection.lean','CI_'),
 ('DodecagonTheta',old/'DodecagonTheta.lean','DT_'),
 ('ThetaTwoCoverage',here.parent/'theta2/ThetaTwoCoverage.lean','TC_'),
 ('ThetaThreeMatching',here/'ThetaThreeMatching.lean','TM_'),
 ('ThetaThreeSelection',here/'ThetaThreeSelection.lean','TS_'),
 ('ThetaThreeUncovered',here/'ThetaThreeUncovered.lean','TU_'),
 ('ThetaTripleMissing',source,'TP_'),
]
declaration=r'^(?:@\[[^\n]*\]\s*)?(?:private\s+)?(?:noncomputable\s+)?(?:abbrev|def|lemma|theorem)\s+(\w+)'
names={ns:{name:prefix+name for name in re.findall(declaration,path.read_text(),re.M)}
       for ns,path,prefix in name_sources}
converted='\n'.join(line for line in raw.splitlines() if not line.startswith(
    ('import ','namespace ','open ','end ThetaTripleMissing','#print ')))
for ns,decls in names.items():
 for name,new in sorted(decls.items(),key=lambda x:-len(x[0])):
  converted=converted.replace(ns+'.'+name,new)
unqualified={}
for ns in ['ThetaThreeMatching','ThetaThreeSelection','ThetaTripleMissing']:
 unqualified.update(names[ns])
for name,new in sorted(unqualified.items(),key=lambda x:-len(x[0])):
 converted=re.sub(r'(?<![\w.])'+re.escape(name)+r'\b',new,converted)
converted=re.sub(r'^(?:private\s+)?(?:lemma|theorem)\s+','have ',converted,flags=re.M)
converted=converted.replace('Type*','Type').replace('/--','/-').replace('/-!','/-')
converted='\n'.join('  '+line if line else '' for line in converted.splitlines())
tail='''
  exact TP_triple_missing_data G hdeg hvt hbip h4 h6 h8 h10 htriple hmissing

#print axioms triple_missing_data
end ThetaTripleMissingInline
'''
inline_out=here/'ThetaTripleMissingInline.lean'
inline_out.write_text(head+body+'\n'+converted+tail)

for kind in ['Public','Inline']:
 module='ThetaTripleMissing'+kind
 prefix='ThetaTripleMissing' if kind=='Public' else 'ThetaTripleMissingInline'
 audit_head=head[:head.index(' := by\n')]
 audit_head=audit_head[audit_head.index('lemma triple_missing_data'):].replace('lemma triple_missing_data','example',1)
 audit='import '+module+'\nopen SimpleGraph\nopen Fin.NatCast\n\n'+audit_head+''' :=
  '''+prefix+'''.triple_missing_data G hdeg hvt hbip h4 h6 h8 h10 htriple hmissing

#print axioms '''+prefix+'''.triple_missing_data
'''
 (here/('ThetaTripleMissing'+kind+'StatementAudit.lean')).write_text(audit)
manifest={'sources':[{ 'file':p.name,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in
                    [source,here/'ThetaThreePublic.lean',here/'ThetaThreeInline.lean']],
          'outputs':[{ 'file':p.name,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in [public_out,inline_out]],
          'transformation':'Public copies frozen declarations sans import/print and normalizes deprecated push_neg to push Not; inline preserves frozen localized helpers and localizes the new branch/triple lemmas, deleting only the outer theta3 premise.'}
here.joinpath('TRIPLE-BUNDLE-MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(manifest['outputs'],indent=2))
