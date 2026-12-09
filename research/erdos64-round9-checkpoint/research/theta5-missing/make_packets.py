"""Untrusted exact-order ground leaf packets; Lean must check all bytes."""
from pathlib import Path
from collections import Counter
import hashlib,json,sys
sys.dont_write_bytecode=True
import packet_core as pc
import make_first_row as order
import face_enumerator_length as fe
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def main():
 targets,progress,full=pc.catalogue()
 phase={r['case']:r for r in json.loads((HERE/'FacePhaseConstraints.json').read_text())}
 inc1=json.loads((HERE/'incidence-step1.json').read_text())['results']
 inc2=json.loads((HERE/'incidence-step2.json').read_text())['results']
 outdir=HERE/'row-packets';outdir.mkdir(exist_ok=True)
 manifest=[]
 for name,seed,root in fe.rows():
  if name=='theta5-seed':continue
  source=HERE/('facesl-'+name+'.json');data=json.loads(source.read_text())
  if name.startswith('stage2-'):
   sourceid=next(t['id']for t in targets if t['name']=='prefix-'+name[7:])
   allowed=[v for(k,g,j),v in progress.items()if k==name+'.json']
  elif name.startswith('incidence1-'):
   group=int(name.split('-')[1]);sourceid=progress[tuple(inc1[group]['ancestry'])]
   allowed=[v for(k,g,j),v in progress.items()if k=='incidence-step1.json'and g==group]
   allowed += [v for(g,j),v in full.items()if g==group]
  else:
   group=int(name.split('-')[1]);sourceid=progress[tuple(inc2[group]['ancestry'])];allowed=[]
  grouped={}
  for leaf in data['leaves']:grouped.setdefault((leaf['starKind'],leaf['starLabel'],leaf['portAt11']),[]).append(leaf)
  for (kind,star,port),leaves in grouped.items():
   n=leaves[0]['oldLabelCount'];edges=list(data['seedEdges'])
   if star is not None:edges.append([root,star])
   graph=fe.adjacency(edges);faces=leaves[0]['faceOrder'];mate={int(k):v for k,v in data['seedMate'].items()}
   contacts=order.ordered_stream(graph,faces,mate,root,port)
   bycontact={tuple(z['contact']):z for z in leaves}
   assert len(contacts)==len(leaves)and set(contacts)==set(bycontact),(name,port)
   tokens=[];witnesses=[]
   for contact in contacts:
    leaf=bycontact[contact];w=leaf['witness'];code=pc.bad_code(w)if w else None
    if code is None:
     choices=[]
     for targetid in allowed:
      codes=pc.next_codes(targets[targetid],leaf['edgesList'],data['baseOldLabelCount'])
      if codes is not None:choices.append((targetid,codes))
     assert choices,(name,star,port,contact,w)
     targetid,codes=choices[0]
     assert targetid>sourceid,(name,sourceid,targetid)
     code='N'+pc.digits([targetid-sourceid-1,*codes]);w={'kind':'next','target':targetid,'codes':codes,'underlyingWitness':w}
    tokens.append(code);witnesses.append(w)
   anchor=mate[root];unused=next(v for v in graph[root]if v not in[anchor,port])
   packet={'case':name,'sourceTarget':sourceid,'targetOffset':sourceid+1,'source':source.name,'sourceSHA256':sha(source),'starKind':kind,'starLabel':star,'oldLabelCount':n,'baseOldLabelCount':data['baseOldLabelCount'],'edges':edges,'center':root,'anchor':anchor,'other':port,'unused':unused,'S':sorted([root,*graph[root]]),'rootTriple':[root,anchor,port,unused],'orientation':{'K0':'center','K1':'mate(center)','K11':'other','matchingFirstEdge':True,'parityAnchorIndex':1,'normalizationModule':'CycleOrientation','normalizationSourceSHA256':sha(HERE/'CycleOrientation.lean')},'faces':faces,'phases':phase[name]['storedPhases'],'phaseConstraints':phase[name]['constraints'],'neighbors':[sorted(graph[u])for u in range(n)],'positivePaths':order.path_matrix(graph),'knownSupports':faces,'orderedContacts':contacts,'tokens':tokens,'input':''.join(tokens),'expectedRemainingInput':[],'witnesses':witnesses}
   filename=f'{name}-star-{star if star is not None else "none"}-port-{port}.json'
   path=outdir/filename;path.write_text(json.dumps(packet,indent=2)+'\n')
   manifest.append({'file':str(path.relative_to(HERE)),'sha256':sha(path),'case':name,'sourceTarget':sourceid,'star':star,'port':port,'leafCount':len(contacts),'tokenKinds':dict(Counter(c[0]for c in tokens)),'nextTargets':sorted({w['target']for w in witnesses if w['kind']=='next'})})
 (HERE/'RowPacketManifest.json').write_text(json.dumps({'status':'untrusted-until-native-checkEnumeration','targetsSHA256':sha(HERE/'CatalogueTargets.json'),'packets':manifest},indent=2)+'\n')
 print(json.dumps({'packets':len(manifest),'leaves':sum(r['leafCount']for r in manifest),'maxLeaves':max(r['leafCount']for r in manifest),'kinds':dict(sum((Counter(r['tokenKinds'])for r in manifest),Counter()))}))

if __name__=='__main__':main()
