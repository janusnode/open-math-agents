"""Reproducible Mathlib-only bundle and exact input source manifest."""
from pathlib import Path
import hashlib, json

here = Path(__file__).resolve().parent
repo = here.parents[2]
sources = [
    repo / '.oma/erdos64-round5/overlap/ThetaPublic.lean',
    repo / '.oma/erdos64-round5/overlap/ThetaSixNoFourth.lean',
    here.parent / 'theta2/ThetaTwoCoverage.lean',
    repo / '.oma/erdos64-round4/girth12-q2/DodecagonArcs.lean',
    repo / '.oma/erdos64-round4/girth12-q2/ShortDetourCycle.lean',
    repo / '.oma/erdos64-round4/girth12-q2/DodecagonSupport.lean',
    repo / '.oma/erdos64-round4/girth12-q2/CleanDodecagonChain.lean',
    here / 'ThetaThreeMatching.lean',
    here / 'ThetaThreeGeometry.lean',
    here / 'ThetaThreeSelection.lean',
    here / 'ThetaThreeUncovered.lean',
]
parts = ['import Mathlib\n\n/-! Standalone proof: in the clean theta3/triple case, an uncovered\nshortest-cycle turn forces clean theta5 or C32. Full turn coverage remains open. -/\n']
manifest = {'transformation': 'Concatenate in listed order; remove import lines and top-level # commands; retain every declaration body unchanged.', 'sources': []}
for source in sources:
    body = source.read_text()
    manifest['sources'].append({'path': str(source.relative_to(repo)), 'sha256': hashlib.sha256(body.encode()).hexdigest(), 'bytes': len(body.encode())})
    kept = [line for line in body.splitlines() if not line.startswith('import ') and not line.startswith('#')]
    parts.append('\n\n-- Source: ' + str(source.relative_to(repo)) + '\n\n' + '\n'.join(kept) + '\n')
out = here / 'ThetaThreePublic.lean'
out.write_text(''.join(parts))
manifest['bundle'] = {'path': out.name, 'sha256': hashlib.sha256(out.read_bytes()).hexdigest(), 'bytes': out.stat().st_size}
here.joinpath('BUNDLE-MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps(manifest['bundle']))
