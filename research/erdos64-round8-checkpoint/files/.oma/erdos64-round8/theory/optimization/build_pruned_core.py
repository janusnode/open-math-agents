from pathlib import Path
import json,re,hashlib,sys
HERE=Path(__file__).resolve().parent;THEORY=HERE.parent
variant=sys.argv[1] if len(sys.argv)>1 else 'ArcPruneLiteral'
manifest=json.loads((THEORY/'SOURCE-MANIFEST.json').read_text())
skip={'FullTurnLengthCertificate','FullTurnHintInputs','FullTurnEfficientHints','BalancedLiteralLookup','FullTurnPackedLengths'}
parts=[];records=[]
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
for name in manifest['core_order']:
 if name in skip:continue
 p=THEORY/'lean'/(name+'.lean');s=p.read_text();original=s
 if name=='FullTurnExecutablePrune':
  a=s.index('section Degree');b=s.index('section Paths',a);s=s[:a]+s[b:]
 if name=='FullTurnHybridRefinement':
  s=s[:s.index('theorem rawPatch_transition_of_lengthEvidence')]+'end FullTurnCertificate\n'
 if name=='FullTurnFoldChecker':s=s.replace('import FullTurnHintInputs\n','')
 s=re.sub(r'(?m)^import .*\n|^#print .*\n','',s);parts.append(s)
 records.append({'module':name,'input_path':str(p),'input_sha256':sha(original),'selected_source_bytes':len(s.encode()),'selected_source_sha256':sha(s)})
p=HERE/(variant+'.lean');s=p.read_text();original=s;s=re.sub(r'(?m)^import .*\n|^#print .*\n','',s);parts.append(s)
records.append({'module':variant,'input_path':str(p),'input_sha256':sha(original),'selected_source_bytes':len(s.encode()),'selected_source_sha256':sha(s)})
source='import Mathlib\n'+''.join(parts)
for forbidden in ['degreePruneBool','lengthDegreePrune','neighborHintsValid','LiteralLookup','packedLengthOracle','optionSet']:
 assert not re.search(r'\b'+forbidden+r'\b',source),forbidden
name='R8'+variant+'Theory';out=HERE/(name+'.lean');out.write_text(source)
report={'status':'additional source pruning; independent strict flat check required','variant':variant,'flat_module':name,'source_bytes':len(source.encode()),'source_sha256':sha(source),'omitted_modules':sorted(skip),'additional_cuts':['FullTurnExecutablePrune.section Degree','FullTurnHybridRefinement.rawPatch_transition_of_lengthEvidence'],'parts':records}
(HERE/(name+'.manifest.json')).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='parts'}))
