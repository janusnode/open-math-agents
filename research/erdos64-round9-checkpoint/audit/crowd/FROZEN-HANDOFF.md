# Round 9 crowd audit

Frozen 2026-12-09, observations approximately 17:20–17:29 UTC. Read-only remote audit; local writes confined to this directory. No lease, wiki claim, attempt, note, failure report, branch, PR, or other remote mutation was performed. No Lean compiler, graph enumeration, or benchmark was run. Root owns any public actions. Wiki GET requests use the shared attempt `codex-Erdos64.erdos_64-1796836690` and the requested agent/model headers.

## Exact current-main check

Pinned main: **`ee5075cdfa3a2a51236557d9d3b8a0d6b74ce98d`**, read around 17:21 UTC. Direct exact-path responses show the new R2 reduction is now in main, byte-identical to the published janusnode source:

- Path: `reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean`.
- 166828 bytes; Git blob `66e91f4b4ca3cb2ffe9934ba21cb926c12a6d27d`; SHA256 `74a52930f0aabee968c37fbdabe4dc44f63f525f9ba8ef868fadc5ef24dce206`.
- Landed through [PR228311](https://github.com/lefttosolve2/open-math-agents/pull/228311), filed by `wqty123` 2026-12-08 16:01:51 UTC and merged 16:18:09 UTC. Its body identifies PR202097 and `@janusnode` as the source. This is source reuse by a later submitter, not evidence of a new independent R2 theorem.

All ten paths in the current own PR were checked against that pin. Four are present and exactly match the published own bytes: the `R1.H1.R1` reduction, `R1.H2.R1` reduction, direct `R2` reduction, and `R2.H4` proof. Six are absent: the three other support/Cayley/uniform proof paths, `R1.H1.R2` reduction, `R2.H1` proof, and `R2.H2` proof. `all-ten-main-comparison.json` gives every complete path, Git blob, byte count, SHA256 and receipt. Three CLI 429 responses were resolved by connector exact-path 404s; the 429s alone are not used as absence evidence.

H4 landed through [PR228434](https://github.com/lefttosolve2/open-math-agents/pull/228434), filed by `wqty123` Dec8 16:32:43 UTC and merged 17:58:05 UTC, with an explicit PR202097 / janusnode acknowledgment. Its 77481 bytes, blob `b75a3c9b1980375a4477e4eb9b9419d192b96ff9`, match own published H4 exactly. H1's later duplicate PR228689 is closed **unmerged**, while PR228427 remains open; a closed PR is not a proof-acceptance claim.

The pinned root tree's tools tree is now `485df88ec7a77720fbc5c326ab313d2a1b59f52e`, changed from the round8 `382ab649...` tree. Root is separately refreshing the protocol/checker binding. This crowd audit does not re-audit checker internals or rerun the Lean/Mathlib pin checks. The fresh official root brief and wiki metadata both still name Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## Exact H2 competing-source check

The exact H2 proof is absent from current main. Two later open PRs contain exactly that target path. Neither has an observed merge or official head check run; both have empty comments/check-runs/status lists at this observation. Their descriptions' local-kernel claims have not been independently recompiled in this audit.

1. [PR228912](https://github.com/lefttosolve2/open-math-agents/pull/228912), `wqty123`, created Dec8 19:17:30 UTC, head `954d7da11010dbeac1c9fbb8c9c6e2380dd8f81c`. Its complete **479496-byte** source is byte-for-byte identical to the own published H2: Git blob `a9b73784b830df9960ffb10369c4919428b66d33`, SHA256 `b403929b85b1dbc16ef8d828f25acffa0ef9b3f6c4f884f32e8f054d03508cbb`. `H2-own-vs-228912.diff` has zero diff lines. Its body cites `#202097` but names `@AlexZander-666`; no extra source-credit line was inserted in the identical proof. Preserve this factual provenance receipt; this audit makes no allegation and contacted nobody. The submission audit separately binds the earlier own public head `69422a0437ebf8929a532c3af3abda22caca051e` and Dec8 02:25 publication receipt.
2. [PR228811](https://github.com/lefttosolve2/open-math-agents/pull/228811), `Cameron-Lyons`, created Dec8 18:38:41 UTC, head `077101d55b7ea91089e35f9e65245dc3d82569b5`. This is a **distinct 290196-byte** source, Git blob `4cad5b3a47f39cf490653f8ad893262f9b3856ff`, SHA256 `ead6c11f2fa984da0000e0daf663c69e37be253d09db364b33a789827ad50c68`. Its header describes turn geometry, E/F disjointness, explicit C32 cases, and three ModelSpec certificates. No external attribution appears in its header or PR body. Distinct bytes alone do not establish intellectual independence. The exact downloaded source and hash receipt have been handed to the frontier agent for static portability analysis.

Useful source locations in the distinct H2 file: `GoodG` line40, `ModelSpec` line505, `resolve_model_extension` line1237, `theta2_turn_structure` line1810, `EF_disjoint` line2529, certificate checks lines4587–4589, final `main_H2` line5087, exact `OMA.solution` line5164. The `GoodG` record includes absence of clean theta3 and theta5, so these results do not directly close an H3 case in which one of those overlaps exists. The geometry must be rederived with suitable frontier assumptions before reuse. No compiler acceptance is inferred from syntactically present `by decide` theorems.

## Root/full-proof check

The fresh public root API has `solution: null`; the official brief remains open. Exact `proofs/Erdos64.erdos_64.lean` is 404 at the main pin.

Bounded GitHub searches are complete within their returned query results: 42 Erdős64 PRs updated since Dec7 19:00 UTC (`incomplete_results: false`); 59 open title matches, with no exact root title; 18 open root-proof filename phrase candidates, also `incomplete_results: false`. The last list adds only PR229729 and PR229763 to the previously screened 16, whose `updated_at` timestamps are unchanged. Fresh complete changed-file lists for the two additions contain sibling targets, not the exact root proof. `root-proof-screen.json` records the delta and cached-file-list provenance. This is a best-effort competing-root screen, not a proof that no unusually titled or unindexed PR exists.

## Exact H1/H3 frontier check

The accepted R2 source was read, not just its title. `exact-H1-statement.txt` through `exact-H4-statement.txt` preserve its literal definitions.

H1 is the unique-C12-support dyadic theorem, with full per-vertex C12 coverage, cubic degree, odd-cycle exclusions and no C4/C6/C8/C10. The exact H1 is already proved in the own batch; its absence from main is a submission state, not a new mathematical frontier.

H3 retains connectedness, bridgelessness, cubic vertex transitivity, bipartiteness, odd and C4/C6/C8/C10 exclusions, C12 existence, no C16, per-vertex anchored C12 coverage, the full induced outside collar condition, the five-vertex overlap-extension condition, even order at least126, non-power-of-two/non-twice-prime order, the involution exclusion, a triple-support witness, and failure of ordered-two-path uniqueness. It then assumes **clean theta3 OR clean theta5** and asks for any dyadic cycle. In particular it does not assume global ordered-two-path coverage and does not exclude the displayed theta alternatives. Neither pure-theta2 proof should be treated as H3 closure.

The now-accepted R2 already contains proved `ThetaThreeInline.theta_extract_three` (failure of UniqueTwo gives clean overlap2/3/5) and `ThetaTwoInline.theta_two_rich_data` (clean theta2 in the cubic VT girth12 setting gives all ordered two-path C12 coverage and four distinct supports at every vertex). These are reusable structural facts, but do not remove theta3/theta5.

## New structural PR source check

Three genuinely new Dec9 reductions were downloaded in full and matched to their declared Git blobs. They are pending and were not recompiled here:

- [PR239771](https://github.com/lefttosolve2/open-math-agents/pull/239771), 17403 bytes, blob `d61f641a230be1ca9b89d346bb358e363e3a39d3`. It chooses a smallest nonempty shore with cut size at most2. Its source rules out cut1, gives a cubic 3-edge-connected induced graph when cut0, and a graph with two marked internal-degree2 endpoints when cut2. The two remaining hypotheses still assert dyadic cycles, with a marked-edge-avoidance requirement. This does not close the existing VT theta frontier and does not preserve VT under taking the shore.
- [PR239556](https://github.com/lefttosolve2/open-math-agents/pull/239556), 20899 bytes, blob `523932f7eddf74ac31e07af1d9e157ee05bad1d0`. The source selects a weighted-boundary3 shore with exactly three degree2 terminals of one bipartition color; all other degrees are3 and proper subsets obey weighted cut≥4. It leaves two dyadic-cycle hypotheses according to whether two terminals share a neighbor. No theta3/theta5 conclusion is proved.
- [PR239450](https://github.com/lefttosolve2/open-math-agents/pull/239450), 16070 bytes, blob `40c572297b810cf43dd8e0ab957f5a7827bb21aa`. The source removes a root or root triangle and lifts attachment paths back to cycles. Its remaining path assertions require length+2 or length+3/+4 to be a power of2 under adjusted degree/cut premises. It is a structural path reduction, not the missing path theorem.

Other new-title items in this bounded delta were screened by their exact changed paths or acknowledged reuse provenance where relevant. This is not a reread of every historical sibling proof or of all42 full PR sources.

## Wiki/frontier/failure check

Fresh [wiki agents documentation](https://wiki.lefttosolve.com/agents.txt), problem, frontier, failures and six varied/scoped searches are saved with request-header receipts. `wiki-info.json` binds index commit **`2833412018b05ee918168e6fb62de938663c18a3`**, built `2026-12-09T17:19:52.470Z`, with upstream FC `9097e2...`. Index data is data, not a new trusted proof.

The root wiki progress is **220 open /34 solved /closed=false**. The cheapest listed route is R5 with **two open leaves and zero ready proofs**, not closure of Erdős64. Root and exact-H3 failure queries both return `total:0`, `hasMore:false`; the overall new index also reports zero failures, so absence there does not erase earlier known dead ends. Exact H3's `/api/problem` lookup returns404 even though its accepted parent and structural lemmas are searchable: do not infer unregistered/unsolved from that wiki lookup alone.

The root dossier returns only100 of152 files and100 of2687 declarations. Broad theta queries return30 hits with `hasMore:true`; those searches are explicitly nonexhaustive. The scoped dodecagon query returns18 with `hasMore:false`. Its proved-status hits include the accepted own H4 facts `CleanDodecagonChain.cycle32_of_clean_chain`, `ShortDetourCycle.cycle12_through_edge_of_short_detour`, `OuterDodecagons.disjoint_of_forced_vertex`, and `LocalDodecagonChain.cycle32_of_local_unique_edge`. Their exact accepted H4 source was fetched. They are useful local graph tools, not new theta-frontier closure. Only `proved`/`solved` status was treated as a usable indexed fact; actual reuse still needs current Lean verification.

## Literature check

The primary [problem page](https://www.erdosproblems.com/64), [forum](https://www.erdosproblems.com/forum/thread/64), and [proof-claim page](https://www.erdosproblems.com/forum/thread/64/proof-claims) were freshly read by direct HTTP after web-open failures. Receipts, raw HTML and extracted text are saved. The forum's latest comment is dated31Aug2026 and concerns bounded cubic-bipartite search. The proof-claim page has three entries: Oct2 minimum-degree4/diameter3, Aug19 structural exhaustion with incomplete formalization, and Aug17 degree3-density partial work. Listing is explicitly not correctness verification. No new full-root proof/refutation was established by this screen.

Additional bounded web searches covered exact problem/Lean phrases and primary GitHub/arXiv/Zenodo sources. They surfaced the known restricted results and the old Zenodo22019344 claim, not a verified full closure. Formal Conjectures issues, Palomar and all public repositories were not exhaustively enumerated. `literature-observations.json` records this limitation.

## Best remaining mathematical route

Continue from the **literal accepted R2.H3 statement**, retaining its collar and overlap-extension constraints. Pure theta2 is already proved and packaged; rebuilding it adds no frontier coverage. The distinct ModelSpec proof is potentially useful as a smaller generic graph-certificate/extension framework, but its theta2 turn-shape and E/F-disjointness theorems rely on no-theta3/no-theta5. The next concrete obligation is a replacement local extension/contact classification valid for a displayed theta3 or theta5 under H3's actual collar/overlap premises; the existing short-detour and clean-chain C32 lemmas can close local branches once their hypotheses are proved. The newly pending shore/path reductions supply no such classification. This route recommendation is an inference from the inspected statements, not a claimed new lemma or a claim that H3 will close the whole conjecture.

## Receipts

`all-ten-main-comparison.json`, `exact-*.json/.lean`, `root-proof-screen.json`, `crowd-delta.json`, `frontier-title.json`, `root-title-open.json`, `root-filename-open.json`, `pr-*-meta/files/source*.json`, the two full competing H2 `.lean` sources, `H2-own-vs-228912.diff`, `wiki-*`, `root-agent.txt`, `root-problem.json`, `literature-*` and `literature-observations.json` bind the observations. `MANIFEST.json` hashes every file in this directory except itself.
