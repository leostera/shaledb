---
name: verify-compaction-commit
description: "Model-check what a shaledb compaction's commit may replace (TLA+, everystate): the manifest's L0 SSTs and sorted runs, the scheduler handing sorted-run ids out again, and jobs the compactor stops tracking while their Workflow still runs (D94, D103), so a late commit never replaces runs that hold newer data (D140). Use after any change to commitCompaction or compactionInputs (lsm-core manifest.ts), planCompactions or planCompactionsAround (size-tiered-compaction-scheduler.ts), CompactionExecutor.prepare, writeOutput's resolvePreparedInputs, or commit (compaction-executor.ts), or the compactor's rules for finishing a job it no longer sees (compactor.ts poll)."
---

# Verify: a compaction's commit

## What is verified, in plain words

- **AckedDataVisible**: every flushed write is readable from the newest manifest, whatever
  compactions committed, on time or late. Harm if broken: acknowledged, flushed rows disappear
  for every reader, and GC then deletes the SSTs that held them.
- **EachWriteOnce**: each flushed write is in at most one SST the manifest names. Harm if broken:
  a read meets the same version twice, and a merge operand is applied twice (D135's class of bug).
- **RunIdsUnique**: no two sorted runs share an id. Harm if broken: the scheduler and the commit,
  which find runs by id, act on the wrong run.

The model's point: an SST id names one immutable object and is never reused, while a sorted-run id
is a position the scheduler hands out again. A merge frees the ids above its destination, and an
L0 compaction takes the id above every run. A job the compactor stopped tracking (unseen for
`compactionLeaseMs`, D94, or its Workflow instance not found, D103) may still commit. Its commit
must decide on the SSTs it merged, not on run ids (D140).

## Run it

```sh
node tools/formal-verification/src/verify.ts compaction-commit   # about a minute
vp run verify                                                    # every formal check
```

Expected: three `✓` lines.

| Config | `Broken` | Expected |
| --- | --- | --- |
| `CompactionCommit.cfg` | `none` | pass (1,117,043 states, 2 job slots, 4 flushes, 1 job lost from the record) |
| `CompactionCommit.cfg` | `runIdsOnly` (the commit before D140) | `AckedDataVisible` |
| `CompactionCommitWide.cfg` | `none` | pass (5,588,809 states, 3 job slots, 3 flushes, 2 jobs lost from the record; about 50 s with 4 workers) |

After the model checks, run `node tools/formal-verification/src/error-branches.ts` (D137). Every
error branch in the functions this model covers needs a row in `docs/coverage-matrix.md`'s
"Error branches in model-covered code" that names one of the actions below, or says why no model
covers it. A branch with no action is a gap in this model: add the action, or record the reason.

## Read a result

everystate prints a failing run's shortest path itself: rerun it in the temp directory
`verify.ts` keeps, with `npx everystate -config run.cfg CompactionCommit.tla` (or `-json` for one
object with the trace). For a chart, use the pstack `/statechart` skill
(`.agents/skills/statechart/SKILL.md`, opened by path; it installs TLC and Java with mise on its
first run) on a scratch copy of the spec and the run's config. Replay a reported path against the
code, one action per step:

| Action | Code |
| --- | --- |
| `Flush` | `DbWriter.flushThen`: `commitL0Flush` adds one L0 SST |
| `Plan(j)` | `CompactorServer` poll: `planCompactionsAround(manifest, running, blocked, options)`, then the job recorded as running and launched (D116) |
| `Prepare(j)` | `CompactionExecutor.prepare`: the newest manifest's SSTs at the job's sources, kept as `inputIds` (D86); `CompactionInputsChangedError` when a source is gone |
| `Write(j)` | `CompactionExecutor.writeOutput`: `resolvePreparedInputs`, then one output SST under a new id |
| `Commit(j)` | `CompactionExecutor.commit` → `ManifestStore.update(commitCompaction)` with `inputs: prepared.inputIds.flat()` |
| `StopSeeing(j)` | the poll finishing a job no progress read saw for `compactionLeaseMs` (D94), or whose instance is not found (D103), while its Workflow still runs |

The run rule in `Plan` takes any group of two or more consecutive free runs; the code picks one of
those groups by size (`includeSizeThreshold`), so the model allows more than the code does. The L0
rule takes every L0 SST at once (the code takes the oldest `maxCompactionSources`).

If a step cannot happen in the code, fix the model. If every step can, it is a bug: report it in
the code's words.

## Edit it

- A new rule for run ids (for example, ids that are never reused) belongs in `NewRunId` and `Plan`.
  Keep `runIdsOnly`: it is the reason the commit checks SST identity.
- A new way for a job to leave the record while it runs belongs in `StopSeeing`.
- Fencing (compactor epochs), the CAS, and GC are other models' (`verify-manifest-cas-fencing`,
  `verify-compactor-object`, `verify-gc-safety`); this one keeps one epoch and applies each commit
  as one atomic edit of the newest manifest, which is what `ManifestStore.update` gives a pure edit.

## Coverage record

Files: `packages/lsm-core/src/manifest.ts` (`commitCompaction`, `compactionInputs`),
`packages/lsm-core/src/size-tiered-compaction-scheduler.ts` (`planCompactionsAround`),
`packages/lsm-cloudflare/src/compaction-executor.ts` (`prepare`, `resolvePreparedInputs`,
`commit`), `packages/lsm-cloudflare/src/compactor.ts` (the poll's D94 and D103 rules). Code-level
tests that bind the steps to the code: `compaction-late-commit.test.ts` (the cross-review's run-id
reuse, and this model's shortest counterexample: an overlapping merge under the same id),
`manifest.test.ts` ("replaces exactly a compaction's inputs, fails when they changed, and is
idempotent").

Last confirmed against the code at the commit that added this skill (D140).
