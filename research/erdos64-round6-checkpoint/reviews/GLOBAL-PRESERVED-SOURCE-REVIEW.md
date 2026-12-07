# Independent exact-source review

Pass for `reductions/Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.lean`, SHA-256 `052cac7227a238f85ea1cfe072a5db39eee31c05c5f428b6e2ae0b8f8e31241e` (152,013 bytes).
The review leaves the fresh official full candidate check to root.

## H3 preservation

H1, H2 and H4 are byte-identical to round5. H3's complete original premise prefix,
including the triple and failure of UniqueTwo, and its dyadic conclusion are
byte-identical. The only new premise is full ordered nonbacktracking two-path
C12 coverage **or** two C12 copies meeting exactly on their aligned indices 0–5.
The latter is a five-edge shared path with two seven-edge complementary paths;
it does not assert an induced union. H3 has 1,774 body characters.

## Main branch

`hthree` receives the same graph and every original argument through `hpath`.
Full coverage supplies `Or.inl`. Otherwise `triple_missing_data` takes only
cubicity, transitivity, bipartiteness, no C4/C6/C8/C10, the original triple and
missing coverage. Its theta5 result supplies `Or.inr`; its C32 result closes the
dyadic conclusion with k = 5. Removing just this branch replacement and H3's
new premise restores all original namespace code, ignoring comments.

## Embedded source fidelity

Both helper blocks equal the exact frozen standalone sources after removal of
only `import Mathlib` and their single `#print axioms` audit command. Their
strict replay receipts, source hashes, independent statement-audit hashes and
logs agree; the logs list only propext, Classical.choice and Quot.sound.
The theta2 helper gives conditional coverage and four-support data. It is not a
proof closing every theta2 case and is not used in the new main branch.

## Definitions and trust

Only H1–H4 are definitions; there are no extra instances or attributes.
The frozen current scanner's forbidden patterns have no hits. All five options
are permitted numeric, scoped resource limits. The only imports are the merged
shared parent and Mathlib; there are no hash commands, strings or NUL bytes.

## Unchanged proofs and proposed delta

All eleven frozen source files have matching SHA-256 hashes and independently
recomputed Git blob IDs from the recorded public-head receipt
`4e235468f63ae96b2351d39b24b6a5c3e5417c5c`. That head's Git objects are absent locally; lazy fetch was
disabled and no fetch was attempted. The proposed ten-file plan changes
only R2, removes the nested H3.R1 reduction, and keeps all six proof blobs and
all three other reduction blobs. All four proposed reductions import only the
merged shared parent and Mathlib. The three proof files staged beside this R2
also remain byte-identical. No remote state or publication is asserted.

## Limits

Coverage and theta5 remain open residual regimes. This does not prove the full
theta2 case, theta5 case, coverage regime or Erdős 64. The finite theta2
redundancy experiment is Python only and is not part of the exact candidate.
The audit made no network calls, candidate edits, lease operations or publication.
