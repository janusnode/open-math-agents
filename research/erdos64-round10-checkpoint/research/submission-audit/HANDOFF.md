# Round10 submission feedback audit

PR202097 is merged, but the batch verdict accepted only 2 of its 10 files.
The authoritative comment is [7577194969](https://github.com/lefttosolve2/open-math-agents/pull/202097#issuecomment-7577194969).
Its merge commit is `75ce5886bd4a81d050ab90a620d19d01627a7a1c`, dated
2026-12-10 06:18:40 UTC. The original submitted head remains
`69422a0437ebf8929a532c3af3abda22caca051e`.

There is no reported Lean mathematical error. One file exhausted the runner's
13G memory allowance; three dependents were excluded because identical
prerequisite files were carried in the batch but not newly landed; four files
were already present on main. The accepted two have credit held or pending.

## File outcomes

In this table, `P` abbreviates `Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1`.
All exact paths, hashes, blob IDs and reasons are in `ACTION-MATRIX.json`.

| Path suffix | Batch outcome | Action |
|---|---|---|
| proofs/P.H1.R1.H2 | Prerequisite not merged in this batch | Confirm absence, strict current check, resubmit unchanged |
| proofs/P.H1.R2.H1 | Merged; credit held until 2026-12-12 06:18 UTC | Do not resubmit |
| proofs/P.H2.R1.H2 | Prerequisite not merged in this batch | Strict current check, resubmit unchanged |
| proofs/P.H2.R2.H1 | Prerequisite not merged in this batch | Strict current check, resubmit unchanged |
| proofs/P.H2.R2.H2 | Fault: out of memory over13G | Preserve source; resource repair or crowd alternative |
| proofs/P.H2.R2.H4 | Single-file rule message; identical file already on main | Exclude from new diff |
| reductions/P.H1.R1 | Single-file rule message; identical file already on main | Exclude from new diff |
| reductions/P.H1.R2 | Merged; credit pending, step_not_registered_yet | Do not resubmit |
| reductions/P.H2.R1 | Single-file rule message; identical file already on main | Exclude from new diff |
| reductions/P.H2.R2 | Single-file rule message; identical file already on main | Exclude from new diff |

## Clean repair batch

Fresh main pin: `b046fdb59c82d53f7c00d211ed23d66b74f30e76`.
The three exact prerequisites are present at that pin, byte-identical to our
submitted versions. The repair batch should carry only these missing proofs:

| Proof suffix | Bytes | SHA256 |
|---|---:|---|
| P.H1.R1.H2 | 135650 | 5fcc3d5ceafbd701566c233f787dc9f7d07a155b877d915b7a689aab69652a4a |
| P.H2.R1.H2 | 41950 | dfbbd0421680138c99a6c840e8f1e888cc53ae87cf1ab1bfa30de18b2dc0a114 |
| P.H2.R2.H1 | 85446 | 9f1c079660b3c2f10ff5395fbaff7c776d82727f11074f02071b44a58c46f38e |

The local files are unchanged under `.oma/erdos64-round8/submission/proofs`.
All 10 original submitted file hashes and Git blobs were verified locally.
The first proof's fresh Contents read was rate limited, so its current absence
must still be resolved. The second and third returned404 at the pinned main.
No current official checks were run by this audit worker.

The fresh `tools/batch_pr.sh` merge planner, lines653–656, rejects a dependent
when its prerequisite is included in the same batch but is not in the landing
set. Only afterward does it consider the prerequisite's existing main path.
This explains the otherwise surprising prerequisite failures when identical
already-main reductions travel in the batch. A new clean batch without those
duplicate prerequisite files avoids this condition. The old merged PR cannot
be used to submit these missing files by pushing to it again.

## Resource alternative and other submissions

Cameron-Lyons PR228811 remains open, unmerged, with no verdict comment, at head
`077101d55b7ea91089e35f9e65245dc3d82569b5`.
Its exact H2 source blob is `4cad5b3a47f39cf490653f8ad893262f9b3856ff`.
This matches the local 290196-byte source SHA256
`ead6c11f2fa984da0000e0daf663c69e37be253d09db364b33a789827ad50c68`,
which passed the unchanged official checker in round9 in96.62seconds.
That earlier local pass is not evidence of present CI acceptance. Do not
duplicate the pending competitor's source as a new credit submission.

Both site pending views were fully inspected: open-rejections returned total0
with next=null; ordinary pending returned only four older credited proofs.
The partially merged batch is absent from that personal view, so its bot
comment must be consulted independently. A top100 own-PR query returned six
records. The only other open own PR is Schur203038; it has no comments or
recorded rejection. No rejected open work was found that needs closure.

## Limits and frozen receipts

Two Contents reads returned429 (`gitmon ... fail-fast:network` and
`haproxy queue timeout`). Their exact errors are saved. The connector exposed
no Retry-After headers. Further GitHub calls stopped immediately, and root was
notified. In addition to the first repair proof, the newly accepted H1.R2.H1
proof's direct Contents read is inconclusive; its acceptance is established by
the merge verdict. Other present/absent rows have successful pinned reads.

This worker made no site/GitHub mutations, took no leases, changed no proof,
and started no compiler. All owned fetch sessions completed. Only new round10
audit files were written. Root owns subsequent checks, repairs and submissions.
