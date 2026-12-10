"""Isolated R9 -> R10 oracle/phase transform; every output needs a fresh Lean check.

This deliberately leaves target lists and encoded leaf streams unchanged.
Each seed owner must restrict targets, reencode N indices, and check both streams.
"""
from pathlib import Path
import hashlib,json,re
HERE=Path(__file__).resolve().parent;REPO=HERE.parents[3]
R9=REPO/'.oma/erdos64-round9'
ALPH='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_'

def leaf_input_expr(text):
    assert all(c in ALPH for c in text)
    value=sum(ALPH.index(c)*64**i for i,c in enumerate(text))
    return f'OddContact.leafChars {len(text)} {hex(value)}'

def packets_for_row(index):
    manifest=json.loads((R9/'theta5-missing/RowPacketManifest.json').read_text())['packets']
    result=[]
    for item in manifest:
        if item['sourceTarget']==index:
            path=R9/'theta5-missing'/item['file']
            assert hashlib.sha256(path.read_bytes()).hexdigest()==item['sha256']
            result.append(json.loads(path.read_text()))
    assert len(result)==2
    return sorted(result,key=lambda p:p['other'])

def successors_for_row(index):
    return sorted({w['target'] for p in packets_for_row(index) for w in p['witnesses'] if w['kind']=='next'})

def remap_packet_input(packet,successors):
    assert len(packet['tokens'])==len(packet['witnesses'])==len(packet['orderedContacts'])
    result=[]
    for token,witness in zip(packet['tokens'],packet['witnesses']):
        if witness['kind']=='next':
            assert token[0]=='N' and ALPH.index(token[1])+packet['targetOffset']==witness['target']
            assert token[2:]==''.join(ALPH[v] for v in witness['codes'])
            token='N'+ALPH[successors.index(witness['target'])]+token[2:]
        else:assert token[0]!='N'
        result.append(token)
    return ''.join(result)

def target_module_source(indices,namespace):
    catalogue={x['id']:x for x in json.loads((R9/'theta5-missing/CatalogueTargets.json').read_text())}
    out=['import OddFoldChecker','',f'namespace {namespace}','open OddContact','']
    indices=sorted(indices)
    for index in indices:
        model=catalogue[index]
        edges='['+','.join(f'({u},{v})' for u,v in model['edges'])+']'
        out.append(f'def target{index} : NextTarget := ⟨{model["vertexCount"]},{edges}⟩')
    for index in indices:
        if index>=26:continue
        successors=successors_for_row(index)
        assert set(successors)<=set(indices)
        out.append(f'def successors{index:02} : List NextTarget := ['+','.join('target'+str(v) for v in successors)+']')
    out.extend([f'end {namespace}',''])
    return '\n'.join(out)

def packed_metadata(index):
    row=next(x for x in json.loads((R9/'theta5-missing/compact/PackedOracleData.json').read_text()) if x['sourceTarget']==index)
    assert hashlib.sha256((R9/'theta5-missing'/row['packet']).read_bytes()).hexdigest()==row['packetSHA256']
    return row

def phase_case(index):
    if index==0:return 'R_stage2_1_2'
    if index==1:return 'R_stage2_1_4'
    if index==2:return 'R_stage2_3_2'
    return 'R_incidence1_'+str(index-3) if index<16 else 'R_incidence2_'+str(index-16)

def phase_module_source(cases):
    source=(R9/'theta3/odd-contacts/RowPhaseCertificatesFast.lean').read_text()
    prefix=source[:re.search(r'^namespace R_',source,re.M).start()]
    blocks={m.group(1):m.group(0) for m in re.finditer(r'namespace (R_\w+)\n.*?end \1\n',source,re.S)}
    cases=list(dict.fromkeys(cases));assert cases
    return prefix+'\n'.join(blocks[n] for n in cases)+'\n#print axioms '+cases[-1]+'.unique\nend OddContact.RowPhaseCertificatesFast\n'

def oracle_interface(n):
    # This exact template passed for n=40; new finite facts still need checking.
    source=(HERE/'PackedOracle40LocalProfile.lean').read_text()
    a=source.index('def next (u v : Fin 40)');b=source.index('#print axioms distance_zero',a)
    return re.sub(r'\b40\b',str(n),source[a:b])

def transform_row_source(source,index,phase_module):
    assert 1<=index<=25 and re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*',phase_module)
    row=packed_metadata(index);n=row['n']
    assert f'abbrev H := OddContact.natEdgeGraph {n} edges' in source
    source=re.sub(r'^import RowPhaseCertificatesFast\n','',source,flags=re.M)
    source='import '+phase_module+'\nimport PackedTraceSoundness\n'+source
    a=source.index('theorem phases_unique');b=source.index('\ndef phase ',a)
    signature=source[a:source.index(':= by',a)+len(':= by')]
    body='''
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.CASE.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs
'''.replace('CASE',phase_case(index))
    source=source[:a]+signature+body+source[b:]
    a=source.index('def paths :');b=source.index('def distance :',a)
    codes='!['+','.join(row['nextHopPackedDecimal'])+']'
    source=source[:a]+f'def codes : Fin {n} → ℕ := '+codes+'\n'+f'def oracle : Fin {n} → Fin {n} → Option (List (Fin {n})) := packedTraceOracle (by decide) codes\n'+source[b:]
    start=re.search(r'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 8000000 in\nprivate theorem path_row0',source)
    assert start
    a=start.start();last='exact (path_lengths u v).trans (Option.some.inj hd)';b=source.index(last,a)+len(last)
    source=source[:a]+oracle_interface(n)+source[b:]
    assert not re.search(r'\bpaths\b',source)
    return source
