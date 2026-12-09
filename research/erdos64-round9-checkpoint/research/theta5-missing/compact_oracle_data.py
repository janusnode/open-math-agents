"""Untrusted packed next-hop data derived from frozen positive-path witnesses."""
from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
rows=[];seen=set();outdir=HERE/'compact';outdir.mkdir(exist_ok=True)
for item in json.loads((HERE/'RowPacketManifest.json').read_text())['packets']:
 p=HERE/item['file'];d=json.loads(p.read_text());source=d['sourceTarget']
 if source in seen:continue
 seen.add(source);paths=d['positivePaths'];n=d['oldLabelCount'];adj=[set(vs)for vs in d['neighbors']]
 dist=[[len(path)-1 for path in row]for row in paths]
 nxt=[[path[1]if len(path)>1 else u for path in row]for u,row in enumerate(paths)]
 assert all((dist[u][v]==0)==(u==v)for u in range(n)for v in range(n))
 assert all(u==v or(nxt[u][v]in adj[u]and dist[nxt[u][v]][v]+1==dist[u][v])for u in range(n)for v in range(n))
 packed=[sum(x*64**v for v,x in enumerate(row))for row in nxt]
 assert all((packed[u]//64**v)%64==nxt[u][v]for u in range(n)for v in range(n))
 rows.append({'sourceTarget':source,'n':n,'packet':item['file'],'packetSHA256':hashlib.sha256(p.read_bytes()).hexdigest(),'nextHopPackedDecimal':[str(x)for x in packed],'distanceLiteral':dist,'nextHopDiagnostic':nxt,'encoding':'cell(u,v)=(Nat(packedDecimal[u])/64^v)%64; target index little-endian','checks':'Python diagnostic only; Lean must prove bounds, zero iff equal, adjacency and exact distance drop.'})
path=outdir/'PackedOracleData.json';path.write_text(json.dumps(sorted(rows,key=lambda r:r['sourceTarget']),indent=2)+'\n')
print(json.dumps({'rows':len(rows),'packedNatDigits':sum(sum(len(x)for x in r['nextHopPackedDecimal'])for r in rows),'bytes':path.stat().st_size,'status':'untrusted-until-Lean-cell-certificates'}))
