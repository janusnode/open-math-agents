from pathlib import Path
import hashlib,json,re
HERE=Path(__file__).resolve().parent
WORK=Path('$WORKSPACE')
SRC=WORK/'audits/erdos64-december7-round7-native/lean'
INV=WORK/'open-math-agents/.oma/erdos64-round7/closure/NATIVE-SOURCE-INVENTORY.json'
inv=json.loads(INV.read_text()); byname={x['module']:x for x in inv['ordered_modules']}
CORE=['FullTurnPatchBridge','ThetaPublic','ThetaSixNoFourth','FullTurnContactIntervals','FullTurnPatternMerge','FullTurnRootedPatterns','FullTurnEnumeration','FullTurnNatAdapter','FullTurnWitnesses','FullTurnWitnessSemantics','FullTurnWitnessParser','FullTurnNextPatch','FullTurnNextParser','FullTurnPatchData','FullTurnCertificateConsumer','FullTurnCatalogueClosure','FullTurnCoverageBridge','ThetaTwoCoverage','InitialThetaTwoPatch','InitialThetaTwoEnumeration','FullTurnRawPatchBridge','FullTurnPruning','FullTurnExecutablePrune','FullTurnMetricPrune','FullTurnHintInputs','FullTurnEfficientHints','GenericHopOracleSound','FullTurnLengthPrune','BalancedLiteralLookup','FullTurnPackedLengths','GenericHopRanks','FullTurnFoldChecker','FullTurnLengthCertificate','FullTurnRefinementTree','FullTurnRefinementSound','FullTurnHybridRefinement','PureThetaTwoStatement']
COMP=['InitialThetaTwoClassification','FullTurnRawCatalogueOrder','FullTurnThetaTwoComposition','FullTurnCheckedStages','FullTurnPureThetaTwo']

def sha(x):return hashlib.sha256(x).hexdigest()
def uncomment(s):
 out=[];i=0;depth=0;line=False;string=False;char=False
 while i<len(s):
  if line:
   if s[i]=='\n':line=False;out.append('\n')
   i+=1;continue
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   elif s[i]=='\n':out.append('\n');i+=1
   else:i+=1
   continue
  if string:
   out.append(s[i])
   if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2;continue
   if s[i]=='"':string=False
   i+=1;continue
  if s.startswith('--',i):line=True;i+=2;continue
  if s.startswith('/-',i):depth=1;out.append(' ');i+=2;continue
  if s[i]=='"':string=True
  out.append(s[i]);i+=1
 assert not depth and not string
 s=''.join(out)
 s=re.sub(r'(?m)^#print .*\n','',s)
 s=re.sub(r'(?m)^ +$','',s)
 s=re.sub(r'\n\s*\n+','\n',s)
 return s.strip()+'\n'

def remove(s,start,end):
 a=s.index(start);b=s.index(end,a);return s[:a]+s[b:]

records=[]
for n in CORE+COMP:
 p=SRC/(n+'.lean');data=p.read_bytes();assert sha(data)==byname[n]['sha256'],n
 s=data.decode(); original=s
 if n=='ThetaPublic':s=''.join(s.splitlines(True)[:655])+'\nend DodecagonTheta\n'
 if n=='ThetaSixNoFourth':s=''.join(s.splitlines(True)[:73])+'\nend ThetaSixNoFourth\n'
 if n=='ThetaTwoCoverage':s='import ThetaSixNoFourth\nnamespace ThetaTwoCoverage\nopen SimpleGraph\n'+''.join(s.splitlines(True)[100:118])+'\nend ThetaTwoCoverage\n'
 if n=='FullTurnWitnesses':s=s[:s.index('def opposite233Edges')]+'\nend FullTurnCertificate\n'
 if n=='FullTurnPatchData':
  s=remove(s,'def decodePairs','structure RawPatchData')
  s=remove(s,'def mkRawPatch','def neighborLabels')
  s=remove(s,'def keyCycleLabel','def cycleEdges12')
  s=remove(s,'def patchExtensionEdges','theorem vertex_bound_of_edges')
 if n=='FullTurnCatalogueClosure':
  s=remove(s,'theorem no_finite_ascending_predicate','private theorem mem_of_index')
  s=remove(s,'theorem catalogue_excluded_of_transitions','theorem catalogue_excluded_of_local_closures')
 if n=='FullTurnPruning':s=remove(s,'def partialGraph','theorem old_path_agrees_with_cycle_path')
 if n=='FullTurnMetricPrune':s=s[:s.index('def extensionPruneBool')]+'\nend Metric\nend FullTurnCertificate\n'
 if n=='FullTurnHintInputs':
  s=remove(s,'def hintValues','def neighborHintsValid')
  s=s[:s.index('def rawHintNeighbors')]+'\nend FullTurnCertificate\n'
 if n=='FullTurnEfficientHints':
  s=s.replace('import FullTurnRawFastCertificate','import FullTurnHintInputs')
  s=remove(s,'def rowHintHop','def HopEntryAdjacent')
 if n=='FullTurnLengthPrune':
  s=s.replace('import FullTurnPruneOrder','import FullTurnMetricPrune')
  s=s[:s.index('def lengthFirstPrune')]+'\nend FullTurnCertificate\n'
 if n=='BalancedLiteralLookup':
  s=s.replace('import FullTurnEfficientHints','import FullTurnHintInputs')
  s=s[:s.index('def LiteralLookup.map')]+'\nend FullTurnCertificate\n'
 if n=='FullTurnFoldChecker':
  s=s.replace('import FullTurnRawFastCertificate','import FullTurnCertificateConsumer\nimport FullTurnRawPatchBridge\nimport FullTurnHintInputs')
  s=s[:s.index('theorem rawPatch_transitionWith_of_folded')]+'\nend FullTurnCertificate\n'
 if n=='FullTurnLengthCertificate':
  s=remove(s,'theorem rawPatch_transitionWith_of_lengthChecked','theorem rawPatch_transitionWith_of_lengthFolded')
 if n=='GenericHopOracleSound':s=remove(s,'theorem traceOldPath_success_head','theorem traceOldPath_valid_of_adjacent_hops')
 if n=='FullTurnThetaTwoComposition':
  s=s.replace('import ThetaTwoCoverage\n','')
  s=s[:s.index('theorem vertex_transitive_theta_two_redundancy_from_checked_stages')]+'\nend FullTurnCertificate\n'
 if n=='PureThetaTwoStatement':s=s.replace('import FullTurnThetaTwoComposition','import FullTurnCoverageBridge')
 if n=='FullTurnCheckedStages':s=(HERE/'templates/FullTurnCheckedStages.lean').read_text()
 if n=='FullTurnPureThetaTwo':
  s=remove(s,'theorem vertex_transitive_theta_two_redundancy','theorem pure_theta_two_coverage_statement')
  s=s.replace('#print axioms vertex_transitive_theta_two_redundancy\n','')
 s=uncomment(s)
 folder='lean' if n in CORE else 'composition'
 out=HERE/folder/(n+'.lean');out.parent.mkdir(exist_ok=True);out.write_text(s)
 records.append(dict(module=n,folder=folder,source_bytes=len(s.encode()),source_sha256=sha(s.encode()),native_bytes=len(data),native_sha256=sha(data),imports=re.findall(r'(?m)^import (\S+)',s),changed=s!=original))
n='R8LocalClosure';p=HERE/'lean'/(n+'.lean');data=p.read_bytes()
CORE.append(n)
records.insert(len(CORE)-1,dict(module=n,folder='lean',source_bytes=len(data),source_sha256=sha(data),native_bytes=None,native_sha256=None,imports=['FullTurnCatalogueClosure'],changed=True))
manifest={'status':'source minimized; kernel checks pending','native_inventory':str(INV),'native_inventory_sha256':sha(INV.read_bytes()),'core_order':CORE,'composition_order':COMP,'source_bytes':sum(x['source_bytes'] for x in records),'core_bytes':sum(x['source_bytes'] for x in records if x['folder']=='lean'),'composition_bytes':sum(x['source_bytes'] for x in records if x['folder']=='composition'),'modules':records}
(HERE/'SOURCE-MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:v for k,v in manifest.items() if k not in ['modules','core_order','composition_order']}))
print('core modules',len(CORE),'composition modules',len(COMP))
