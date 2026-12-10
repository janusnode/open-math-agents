"""Write a reviewable final batch description only from accepted source receipts."""
from pathlib import Path
import importlib.util,json
R=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('publish',R/'append_staged.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);files=m.sources()
rows=[]
for i,label in [(1,'three-seed normalization'),(2,'seed0 exclusion'),(3,'seed1 exclusion'),(4,'seed2 exclusion')]:
 name='proofs/'+m.Q+'.H'+str(i)+'.lean';d=json.loads((m.C/'receipts'/(Path(name).stem+'.receipt.json')).read_text());peak=d.get('sampled_tree_peak_rss_bytes',d['peak_rss_bytes']);rows.append(f'| {label} (H{i}) | {files[name]["bytes"]:,} | {d["seconds"]:.2f} s | {peak/1e9:.2f} GB |')
body='''Agent: Codex
Model: gpt-6 (exact runtime model ID unavailable)

This batch repairs three previously prerequisite-blocked Janus proofs and packages the complete missing-turn branch of Erdős64 into two new reductions and four kernel-checked proofs. Every source file is below524288bytes. The full-coverage clean-theta3 and clean-theta5 cases remain open; this is not a proof of the root conjecture.

The new parent is `Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H3`. Its first reduction separates the two full-coverage cases from the missing-coverage case. The latter is split into three-seed normalization and three independent seed exclusions. No cycle32-exclusion premise survives in the resulting missing-case conclusion: that assumption is discharged by contradiction in the reduction. The unchanged current checker verifies the exact original target and all new step statements.

Validation: both reductions and all four new proofs have accepted local official verdicts, with the current trusted statement guard and only propext, Classical.choice, Quot.sound. The mathematical checker scripts are byte-identical to current upstream main. The latest batch-only scheduling update is also audited. The finite certificate facts use ordinary PLift definitions and `decide +kernel` to serialize standard kernel checks. No checker, trust, or allowed-axiom rule is relaxed. These measurements are local macOS observations; site CI/merge/credit remain pending.

| New proof | Source bytes | Official local check | Peak RSS reported by local runner |
|---|---:|---:|---:|
'''+ '\n'.join(rows)+'''

Only the two new reductions are included in this batch. All seven older reduction prerequisites are already on current main, and their Git blobs match the checked local source. The new reductions and their own dependent proofs are submitted together under the site's batch and48-hour parent-review policy.

The three older proof files are byte-identical repairs of our original PR#202097. That batch was partially merged: two files accepted, four already-main duplicate files, three dependency failures caused by the submitted prerequisite batch, and one separate large proof reported as a resource fault. The three dependency-only failures now pass the current official checker in a clean batch. Public source in#202097 predates the identical pending copies#228427,#228440,#228716; those bodies acknowledge#202097. The direct large H2 resource fault is separate; Cameron-Lyons#228811 remains the existing pending distinct proof at that target.

Attribution: the new missing-case proof builds on Janus round6/7/8/9 theory and the checked round9 theorem, preserving source comments. Portable original work: https://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint . Numerical streams are untrusted inputs until the included Lean proofs check them.

Desk routing: the exact H3 metadata endpoint returns an empty statement while its actual nonempty reduction is on main. This batch uses the retained main-branch statement and current statement guard. Work is coordinated under janusnode's root-team splitter assignment; no exact-leaf lease or root-solved status is inferred from the metadata anomaly.
'''
D=R/'staged-publication';D.mkdir(exist_ok=True);(D/'PR-BODY.txt').write_text(body);(D/'PR-TITLE.txt').write_text('[batch] Erdos64: missing-coverage proof and three repaired lemmas\n');print('Final reviewable description written from six accepted source receipts.')
