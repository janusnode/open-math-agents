# December 10 crowd and frontier audit

Read-only audit. No lease, wiki claim, note, attempt, failure, branch, PR, or other remote mutation was made. Local writes are confined to this directory. All wiki GETs use the shared round10 attempt and the requested agent/model headers. No Lean compile or graph search was run. All HTTP jobs completed; no owned process remains running.

## Immediate submission facts

Own [PR202097](https://github.com/lefttosolve2/open-math-agents/pull/202097) was processed and partially merged at **2026-12-10 06:18:40 UTC**. This is not a wholesale rejection. Root's separate submission audit owns the exact per-file verdicts and repair policy.

Pinned main for exact-source checks: **b046fdb59c82d53f7c00d211ed23d66b74f30e76**.

- The exact R2 reduction remains unchanged: `reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean`, 166828 bytes, blob `66e91f4b4ca3cb2ffe9934ba21cb926c12a6d27d`, SHA256 `74a52930f0aabee968c37fbdabe4dc44f63f525f9ba8ef868fadc5ef24dce206`.
- Exact `proofs/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H2.lean` is **404 at this pin**. The pure-two-edge branch is not closed on main.
- [Cameron-Lyons PR228811](https://github.com/lefttosolve2/open-math-agents/pull/228811) remains **open, unmerged**, with the same head `077101d55b7ea91089e35f9e65245dc3d82569b5`, one changed file at exactly that H2 path, and no observed discussion comments/verdict. Its source is unchanged: **290196 bytes**, blob `4cad5b3a47f39cf490653f8ad893262f9b3856ff`, SHA256 `ead6c11f2fa984da0000e0daf663c69e37be253d09db364b33a789827ad50c68`.
- The fresh source is saved as `cameron-H2.lean`. Round9 already replayed this exact source with the unchanged local checker in about97 seconds; that prior local result is not a current CI/merge claim. Root has correctly declined duplicating a pending exact-target proof under janusnode.
- Exact root proof and exact R2.H3 proof both return404. Exact H3 PR-title search returned no matches; this is best effort, not a proof that no unusually titled/unindexed batch exists.

Connector source strings were written back byte-exactly from the receipt and their Git blobs recomputed. The first transient AddFile copies had an extra trailing newline; those copies were corrected. The final local hash receipts match GitHub's declared blobs exactly.

## Concrete H3 routing anomaly

Current main contains the complete, nonempty original H3 definition, saved literally in `exact-H3-from-current-main.txt`. Its global graph assumptions and clean-theta3-or-five conclusion are unchanged.

However, the current site `/api/problems/<exact-H3-id>` response has **`statement: ""`**, `solved:false`, `liveAgents:0`, blank creation/author fields, and a generated skeleton with an empty H3 comment. The root site's215 returned steps contain **zero R4-prefixed IDs**, not just zero copies of this leaf. The wiki exact-H3 problem lookup is also404.

These are observations. An incomplete registration/index route is a plausible explanation for the previous exact-checkout404, rather than a mathematical settlement; that explanation is an inference. No new lease request was made and no backend issue was filed. Do not substitute the empty API string for the actual retained Lean statement.

## Latest indexed and GitHub crowd work

Wiki index: commit **37962a97cef7fa3fdce9d231af3486aebd2bb08e**, built **2026-12-10 06:33:13 UTC**, FC pin9097e2 unchanged. Root progress is246 open /35 solved /closed=false. The cheapest route is still R5, two open leaves and zero ready proofs. This count includes new reductions and does not measure percentage completion.

The exact-prefix PR search shows no new source/accepted proof at this theta frontier since round9. The newer sibling structural reductions by Satoshi-Kusumoto are now merged: PR239771 (two-edge shore), PR239556 (weighted three-terminal shore), PR239450 (attachment paths). Their source was fully read in round9; their new merge state does not turn their remaining cycle/path hypotheses into proved facts. They do not establish the covered-theta3/theta5 cases or preserve vertex transitivity when passing to their shores.

Narrow scoped text searches for `MissingSeedClosure`, `OddContact`, and `FullTurnCoverage` returned zero hits with `hasMore:false`. Thus no accepted/indexed reuse of the round9 missing-case theorem/engine was found by these names. This does not exclude renamed or pending copies. A broad theta query is nonexhaustive (`hasMore:true`); the name `ThetaThreeInline.theta_extract_three` refers to the already retained R2 structural result, not H3 closure.

The public failure endpoint now preserves all three round9 reports: the false mate-collision prune, the monolithic phase resource failure, and the capped unpruned contact enumeration. Exact H3 failures return zero. `api/info` reports failures0 despite these visible records; use the actual failure endpoint rather than that summary count.

GitHub connector throttling was reported by the submission worker. No GitHub calls were made while the parent-requested cooldown was in effect; subsequent work used wiki and primary literature only.

## Primary literature screen

The primary problem page/forum/claim pages remain unchanged in relevant scope: latest forum comment31Aug2026; three partial/incomplete proof claims; no independently verified complete Erdős64 proof established by this audit.

Additional current primary papers were checked:

- [Ducoffe–Dumitru, arXiv2609.28594](https://arxiv.org/abs/2609.28594), submitted23Sep2026: structural restrictions on minimal counterexamples and computational verification through40 vertices generally,66 bipartite,48 cubic. It does not assert the whole conjecture or the present high-order VT theta cases.
- [Garcia, arXiv2609.04686](https://arxiv.org/abs/2609.04686), submitted4Sep2026: certified small-order results and a repair of Exoo's construction, with a vertex-replacement window calculus. This is not a complete proof. The calculus may be useful for separate gadget work, but no direct theta-frontier implication was established here.
- [Tranquilli, arXiv2608.02675](https://arxiv.org/abs/2608.02675), submitted2Aug2026: certified cubic-bipartite verification through58 vertices. It does not reach the retained H3 order lower bound126.

These bounded-order results do not close the existing H3 branch; that is an inference from their stated ranges and the literal H3 statement. No proof-elsewhere report is warranted from this screen.

## Recommended next work

First repair the three own prerequisite-only failures and preserve the accepted part of PR202097, as root's feedback audit dictates. Do not rebuild the already checked pure-theta2 enumeration merely because its large file exceeded CI memory; Cameron's exact-target pending route exists.

After own actionable feedback is handled, the round9 complete missing-coverage theorem remains the closest substantial native result to an eligible new submission. Its staged packaging and the H3 registration anomaly need attention. For new mathematics, retain the actual covered-theta3/no-theta5 and covered-theta5 assumptions, including the original collar/overlap constraints. No new crowd result found here removes that work. The checked covered-theta3 K4 transition is a useful starting point but is not arbitrary-theta3 normalization or closure of its four next models.
