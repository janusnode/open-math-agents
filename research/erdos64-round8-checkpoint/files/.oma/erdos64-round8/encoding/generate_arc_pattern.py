"""Rebind immutable six-bit jobs to arc pruning and rank-only input certificates.
Generated source remains untrusted until fresh strict Lean checks succeed.
"""
from pathlib import Path
import hashlib,json,re,sys
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for s in map(int,sys.argv[1:]or['18']):
 old=HERE/f'Raw{s}SixWhole.lean';text=old.read_text()
 text=text.replace(f'import Raw{s}FastInputs\nimport Raw{s}CompactLengthInputs',f'import RankInputs{s}\nimport ArcPrune')
 text=text.replace(f'lengthDegreePrune raw{s}FastNeighbors raw{s}CompactLengthOracle',f'arcPrune raw{s}CompactLengthOracle')
 marker='set_option maxHeartbeats 0\n'
 position=text.index(marker)+len(marker)
 text=text[:position]+f'''abbrev raw{s}EdgeValues : List (ℕ×ℕ) := rawPatch{s}.target.edges
theorem raw{s}_edge_values : rawPatch{s}.target.edges=raw{s}EdgeValues := rfl
'''+text[position:]
 text=text.replace('rawPatch_transition_of_lengthEvidence','rawPatch_transition_of_arcEvidence')
 text=text.replace(f'    raw{s}FastNeighbors raw{s}FastOracle raw{s}CompactLengthOracle\n    raw{s}_fast_neighbors_valid raw{s}_fast_oracle_valid raw{s}_compact_length_summary',f'    raw{s}FastOracle raw{s}CompactLengthOracle\n    raw{s}_fast_oracle_valid raw{s}_compact_length_summary')
 assert f'raw{s}FastNeighbors'not in text and f'raw{s}_fast_neighbors_valid'not in text
 target=HERE/f'Raw{s}ArcWhole.lean';target.write_text(text)
 rec={'stage':s,'status':'UNTRUSTED until strict bound receipt','base_source':str(old),'base_sha256':sha(old),'source_bytes':target.stat().st_size,'source_sha256':sha(target),'imports':re.findall(r'^import (\S+)',text,re.M),'ground_checks':len(re.findall(r'by decide \+kernel',text))}
 (HERE/f'RAW{s}-ARC-GENERATION.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
