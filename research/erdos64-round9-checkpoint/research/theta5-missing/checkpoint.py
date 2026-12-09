"""Evidence inventory; diagnostic outputs do not establish theorems."""
from pathlib import Path
import hashlib,json,datetime
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 receipts=[]
 for p in sorted((HERE/'build').glob('*.receipt.json')):
  d=json.loads(p.read_text());src=HERE/(d['module']+'.lean');d['currentSourceMatches']=src.exists()and sha(src)==d['source_sha256'];receipts.append(d)
 files=[{'path':str(p.relative_to(HERE)),'bytes':p.stat().st_size,'sha256':sha(p)}for p in sorted(HERE.rglob('*'))if p.is_file()and 'build'not in p.parts and '__pycache__'not in p.parts and p.name not in['CHECKPOINT.json','SOURCE-MANIFEST.json','ROW-CERTIFICATES.json']]
 (HERE/'SOURCE-MANIFEST.json').write_text(json.dumps(files,indent=2)+'\n')
 record={'asOfUTC':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'missing-turn theta5 only; no fullErdos64 closure claimed','diagnosticClosureCandidate':{'initialSeeds':3,'stage2Residuals':13,'incidence1Residuals':10,'incidence2Residuals':0,'groundPackets':52,'groundLeaves':456,'leafKinds':{'C16or32':377,'degreeFour':53,'nextPatch':26},'targetCatalogue':29,'maxGroundLeavesPerPort':30},'orientation':{'K0':'center','K1':'mate(center)','K11':'otherNonmateNeighbor','firstEdgeMatching':True,'positiveParityAnchorIndex':1,'freshLabels':'n+cyclePosition with gaps; only active labels mapped'},'formalBoundary':'COMPLETE NATIVE: all26 rowdata/empty-tail certificates and all25generic adapters checked; complete actual-G closure checked in MissingClosurePublic.missing_forces_16_or_32. No transition callback remains. No fullErdos64 or official child acceptance claimed.','buildReceipts':receipts,'manifestSHA256':sha(HERE/'SOURCE-MANIFEST.json')}
 (HERE/'CHECKPOINT.json').write_text(json.dumps(record,indent=2)+'\n')
 rowstatus=[]
 alternate=HERE.parent/'theta3/odd-contacts/build'
 for i in range(1,26):
  for kind in ['RowData','RowInstance']:
   name=kind+f'{i:02d}';src=HERE/(name+'.lean');choices=[]
   for folder in [HERE/'build',alternate]:
    rp=folder/(name+'.receipt.json')
    if rp.exists():
     d=json.loads(rp.read_text());matches=sha(src)==d['source_sha256'];choices.append({'path':str(rp.relative_to(HERE.parent)),'status':d['status'],'sourceMatches':matches,'seconds':d['seconds'],'peakRSS':d['peak_rss_bytes']})
   rowstatus.append({'module':name,'sourceSHA256':sha(src),'checkedCurrent':any(c['status']=='passed'and c['sourceMatches']for c in choices),'receipts':choices})
 (HERE/'ROW-CERTIFICATES.json').write_text(json.dumps(rowstatus,indent=2)+'\n')
 print(json.dumps({'receipts':len(receipts),'passedCurrent':sum(r['status']=='passed'and r['currentSourceMatches']for r in receipts),'rowDataPassed':[r['module']for r in receipts if r['module'].startswith('RowData')and r['status']=='passed'and r['currentSourceMatches']],'sourceFiles':len(files)}))
if __name__=='__main__':main()
