"""Re-encode identical pooled witnesses for the checked direct-word callback."""
from pathlib import Path
import os,re,sys
HERE=Path(__file__).resolve().parent
limit=int(os.environ.get('OMA_WORD_LEAF_LIMIT','24'));tag='Word'+str(limit)
generic=(HERE/'PackedSixHybrid.lean').read_text().replace('import PooledSixCore','import WordFoldCore')
generic=generic.replace('sixFoldLeaf_sound','wordFoldLeaf_sound').replace('sixFoldLeaf','wordFoldLeaf').replace('refinementEvidence_of_sixEnumeration','refinementEvidence_of_wordEnumeration')
(HERE/'PackedWordHybrid.lean').write_text(generic)
source=(HERE/'generate_six_pattern.py').read_text()
source=source.replace('Raw{s}Six','Raw{s}'+tag).replace('raw{s}Six','raw{s}'+tag)
source=source.replace('raw{s}_six_checked','raw{s}_word_checked')
source=source.replace('RAW{s}-SIX-PATTERN-GENERATION','RAW{s}-'+tag.upper()+'-PATTERN-GENERATION')
source=source.replace('PackedSixHybrid','PackedWordHybrid')
source=source.replace("os.environ.get('OMA_PATTERN_LEAF_LIMIT','96')",str(limit))
begin=source.index('def pack_code(code):');end=source.index('leaflimit=',begin)
source=source[:begin]+'''def pack_code(code):
 return (63<<(6*len(code)))+sum(alphabet.index(c)<<(6*j)for j,c in enumerate(code))
def unpack_code(word):
 out=[]
 for _ in range(64):
  if word==63:return ''.join(out)
  assert word>=64
  out.append(alphabet[word%64]);word//=64
 raise AssertionError('fuel')
'''+source[end:]
exec(compile(source,str(__file__),'exec'),globals())
for s in map(int,sys.argv[1:]or['18']):
 target=HERE/f'Raw{s}{tag}Whole.lean';text=target.read_text()
 text=text.replace(f'import Raw{s}FastInputs\nimport Raw{s}CompactLengthInputs',f'import RankInputs{s}\nimport ArcPruneLiteral')
 text=text.replace(f'lengthDegreePrune raw{s}FastNeighbors raw{s}CompactLengthOracle',f'literalArcPrune raw{s}CompactLengthOracle')
 marker='set_option maxHeartbeats 0\n';position=text.index(marker)+len(marker)
 text=text[:position]+f'''abbrev raw{s}EdgeValues : List (ℕ×ℕ) := rawPatch{s}.target.edges
theorem raw{s}_edge_values : rawPatch{s}.target.edges=raw{s}EdgeValues := rfl
'''+text[position:]
 text=text.replace('rawPatch_transition_of_lengthEvidence','rawPatch_transition_of_literalArcEvidence')
 text=text.replace(f'    raw{s}FastNeighbors raw{s}FastOracle raw{s}CompactLengthOracle\n    raw{s}_fast_neighbors_valid raw{s}_fast_oracle_valid raw{s}_compact_length_summary',f'    raw{s}FastOracle raw{s}CompactLengthOracle\n    raw{s}_fast_oracle_valid raw{s}_compact_length_summary')
 target.write_text(text)
 meta=HERE/f'RAW{s}-{tag.upper()}-PATTERN-GENERATION.json';data=json.loads(meta.read_text())
 data['pre_arc_whole_sha256']=data['whole_sha256'];data['whole_sha256']=sha(target);data['whole_bytes']=target.stat().st_size
 data['word_codec']='little-endian 6-bit alphabet digits, exact high sentinel 63; witness order/IDs unchanged'
 meta.write_text(json.dumps(data,indent=2)+'\n')
 rec={'stage':s,'status':'UNTRUSTED until strict bound receipt','leaf_group_limit':limit,'source_bytes':target.stat().st_size,'source_sha256':sha(target),'imports':re.findall(r'^import (\S+)',text,re.M),'generic_sha256':sha(HERE/'PackedWordHybrid.lean')}
 (HERE/f'RAW{s}-{tag.upper()}-GENERATION.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
