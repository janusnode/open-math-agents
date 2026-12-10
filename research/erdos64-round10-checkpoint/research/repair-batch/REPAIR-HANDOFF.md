# Three checked repairs; competing submissions detected

All three original proof files are byte-identical to the prior submitted
versions and now have **accepted** verdicts from the unchanged current official
checker. Each verdict contains `OMA guard: ok` and exactly `propext`,
`Classical.choice`, and `Quot.sound`. All 11 checker-tool Git blobs match current
main pin `b046fdb59c82d53f7c00d211ed23d66b74f30e76`, including the new trusted
guard `b706f59bb5a3532a0bbff16dc0ca4003d4095aa2`.

All seven staged ancestor reductions match that main pin. The complete,
nontruncated proof tree also confirms that these three proofs are absent.
The provisional source-freshness caveat is therefore resolved.

| Proof suffix | Bytes | Official check time | Result |
|---|---:|---:|---|
| H1.R1.H2 | 135650 | 59.25 s | Accepted, guard and standard axioms verified |
| H2.R1.H2 | 41950 | 30.74 s | Accepted, direct checker exit0 |
| H2.R2.H1 | 85446 | 22.98 s | Accepted, direct checker exit0 |

The common prefix is `Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1`.
Exact file paths, hashes and rooted targets are recorded in
`receipts/FRESH-CHECK-STATE.json` and the three `.verdict.json` files.
No mathematical repair was required. `REPAIR-PAIRS.json` is empty.

For the first proof, an optional `/usr/bin/time -lp` wrapper failed its
post-check resource query: `time: sysctl kern.clockrate: Operation not permitted`.
The official accepted JSON was already written with a successful target guard
and axiom audit. Its underlying checker exit status was not separately captured;
no status or memory figure is invented. This measurement-only issue is preserved
in `MEASUREMENT-WRAPPER-FAULT.json`. The last two checks ran directly, with exit0
and wait4 resource observations of about6.76GB and6.86GB on macOS. Those figures
are not Linux cgroup peaks or CI acceptance evidence.

## Final Step0 screening blocks an automatic new batch

The sequential GH CLI fallback completed nine read-only requests after the
connector cooldown. All returned200. Each target already has an exact open PR
to main with a complete one-file changed-file list:

| Proof suffix | Exact open PR | Head |
|---|---|---|
| H1.R1.H2 | [228440](https://github.com/lefttosolve2/open-math-agents/pull/228440) | 2598689010f1cb5abf3b32b8e0ac2836a55718c9 |
| H2.R1.H2 | [228716](https://github.com/lefttosolve2/open-math-agents/pull/228716) | a2cbcaf538516f6c8dc060e6c246568cf6520ac7 |
| H2.R2.H1 | [228427](https://github.com/lefttosolve2/open-math-agents/pull/228427) | fd4489e534a40999696f23d6abcd1f84a4221f40 |

Do not blindly open a duplicate repair batch. Root owns the decision whether an
explicit repair override is warranted after inspecting these pending sources and
their provenance. The source proofs are locally ready if that route is chosen;
any new diff must carry only selected missing proofs, without identical already-main
reductions or H4. The earlier PR202097 is already merged and cannot submit these
files by being pushed again.

All source, checker, catalogue and ancestor bindings, official verdicts, network
headers and screening results are saved. No site/GitHub mutation was performed.
All owned checker and fetch sessions finished; no processes remain running.

Subsequent provenance inspection is complete: all three pending PRs are exact
copies of the earlier Janus proofs and acknowledge PR202097. See
`PROVENANCE-HANDOFF.md` and its immutable source/blob evidence. Root can make
the intentional original-submission repair decision from these facts.
