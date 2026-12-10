# Pending exact-target sources are copies of the earlier Janus proofs

All three pending exact-target PRs are by `wqty123`. Each adds one file to main;
its file blob is byte-identical to the corresponding proof in Janus PR202097.
Each PR body explicitly describes adaptation from the stalled/no-checker
PR202097 artifact. Two bodies name `@janusnode` explicitly.

| Target suffix | Pending PR | Created, UTC | Source blob |
|---|---|---|---|
| H1.R1.H2 | 228440 | 2026-12-08 16:34:27 | f6965e018c0cc7dd1bb702bdd5c11015fb2d39f8 |
| H2.R1.H2 | 228716 | 2026-12-08 18:02:35 | 2b109d182118db31dc9889e4fb8c52392c81290a |
| H2.R2.H1 | 228427 | 2026-12-08 16:29:29 | 14f35b22f8511bd6f90677e0c081bb84836ddc46 |

The common prefix is `Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1`.
Their heads remain exactly those verified in the final Step0 screen.
The sanitized attribution text, authors, dates, file status and blob comparisons
are in `receipts/COMPETITOR-PROVENANCE.json`. Lease text was redacted.

Janus PR202097 was opened on December6. More specifically, the existing round8
public readback receipt, dated **2026-12-08 02:25:44.317791 UTC**, binds all three
exact proof blobs and SHA256 hashes to public head
`69422a0437ebf8929a532c3af3abda22caca051e`, more than fourteen hours before
these pending PRs were created. The relevant receipt fields and immutable source
URLs are preserved in `receipts/OWN-ORIGINAL-PUBLICATION.json`.
This saved timestamp is ordinary provenance evidence, not a cryptographic
publication timestamp; the later PRs' own attribution text independently
identifies PR202097 as their source.

Thus a new Janus submission would repair Janus's previously submitted proofs;
it would not import newer independent work from these three PRs. Source reuse
is permitted by the project licence, and no misconduct claim is made. Root
owns the decision whether the user's explicit repair request warrants an
intentional override of the normal duplicate-PR default. No comments, requests
to other authors, or other remote mutations were made by this worker.

All three original files already pass the fresh current official checker, new
rooted target guard, and standard-axiom audit. All seven current-main ancestors
and all three missing proof paths are verified. The only remaining action is
root's submission-policy decision and, if chosen, preparing a clean new batch
containing just the selected original proof files.
