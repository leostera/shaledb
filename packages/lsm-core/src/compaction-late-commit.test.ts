/**
 * A compaction its compactor stopped tracking (D94: unseen for compactionLeaseMs; D103: its
 * Workflow instance not found) can still commit. The commit must then be refused once other jobs
 * replaced its inputs, even under the same sorted-run ids, which the scheduler hands out again
 * (D140, found by the 2026-11-27 cross-review; `CompactionCommit.tla`).
 */
import { Option, Result } from "effect";
import { describe, expect, it } from "vite-plus/test";

import { DatabaseId, SortedRunId, SstId } from "./ids.ts";
import {
  type CompactionJob,
  commitCompaction,
  compactionInputs,
  DEFAULT_DATABASE_OPTIONS,
  initialManifest,
  type Manifest,
  replaceManifestFields,
  type SortedRun,
  type SstHandle,
} from "./manifest.ts";
import {
  DEFAULT_SIZE_TIERED_COMPACTION_OPTIONS,
  planCompactions,
} from "./size-tiered-compaction-scheduler.ts";

const DB = DatabaseId.make("orders");
const ulid = (n: number) => SstId.make(`01JD${String(n).padStart(22, "0")}`);
const sst = (n: number): SstHandle => ({
  id: ulid(n),
  firstKey: Uint8Array.of(0),
  lastKey: Uint8Array.of(255),
  sizeBytes: 1000,
  rowCount: 10,
  metaOffset: 900,
  metaLength: 100,
  owner: Option.none(),
  view: Option.none(),
});
const run = (id: number, ...ssts: ReadonlyArray<number>): SortedRun => ({
  id: SortedRunId.make(id),
  ssts: ssts.map(sst),
});
const withRuns = (...sortedRuns: ReadonlyArray<SortedRun>): Manifest =>
  replaceManifestFields(
    initialManifest(DB, { keyRange: Option.none(), databaseOptions: DEFAULT_DATABASE_OPTIONS }),
    { sortedRuns },
  );
const options = { ...DEFAULT_SIZE_TIERED_COMPACTION_OPTIONS, maxConcurrentCompactions: 1 };
const only = (manifest: Manifest) => {
  const [job] = planCompactions(manifest, [], options);
  if (job === undefined) throw new Error("no compaction planned");
  return job;
};
/** A job prepared on `planned` (its inputs resolved there), committed on `manifest`. */
const commit = (
  manifest: Manifest,
  planned: Manifest,
  jobId: string,
  job: CompactionJob,
  out: number,
) =>
  commitCompaction(manifest, {
    compactorEpoch: manifest.compactorEpoch,
    jobId,
    job,
    inputs: compactionInputs(planned, job),
    outputs: [sst(out)],
  });
const runIds = (manifest: Manifest) => manifest.sortedRuns.map((sortedRun) => sortedRun.id);
const sstIds = (manifest: Manifest) =>
  new Set(manifest.sortedRuns.flatMap((sortedRun) => sortedRun.ssts.map((handle) => handle.id)));

describe("a compaction its compactor stopped tracking that commits late (D94, D103, D140)", () => {
  it("is refused after its sorted-run ids were reused by later compactions", () => {
    // Four sorted runs (newest first), one SST each: the scheduler merges them into run 1.
    const start = withRuns(run(4, 104), run(3, 103), run(2, 102), run(1, 101));
    const zombie = only(start);
    expect(zombie.sources.map((source) => source._tag === "SortedRun" && source.id)).toEqual([
      4, 3, 2, 1,
    ]);
    // The compactor stops seeing the job, finishes it (D94/D103), and plans the same merge again.
    let manifest = Result.getOrThrow(commit(start, start, "replanned", only(start), 200));
    // Three L0 compactions follow: each goes into the next run id, 2, 3, then 4.
    for (const round of [0, 1, 2]) {
      manifest = replaceManifestFields(manifest, {
        l0: [0, 1, 2, 3].map((index) => sst(300 + round * 10 + index)),
      });
      const job = only(manifest);
      manifest = Result.getOrThrow(commit(manifest, manifest, `l0-${round}`, job, 400 + round));
    }
    expect([...runIds(manifest)].sort((a, b) => a - b)).toEqual([1, 2, 3, 4]);
    expect([101, 102, 103, 104].some((n) => sstIds(manifest).has(ulid(n)))).toBe(false);
    // Accepting the late commit would replace runs 1..4, and with them every row the three L0
    // compactions and the replanned merge wrote.
    const late = commit(manifest, start, "zombie", zombie, 999);
    expect(Result.isFailure(late) && late.failure._tag).toBe("CompactionInputsChangedError");
  });

  it("is refused after an overlapping merge replaced one of its runs under the same id", () => {
    // CompactionCommit.tla's shortest counterexample: the late job merged runs 1 and 0; once it
    // left the record, runs 2 and 1 merged into run 1. Runs 0 and 1 still exist, so ids alone
    // let the late job replace run 1, losing what run 2 held.
    const start = withRuns(run(2, 102), run(1, 101), run(0, 100));
    const zombie: CompactionJob = {
      sources: [
        { _tag: "SortedRun", id: SortedRunId.make(1) },
        { _tag: "SortedRun", id: SortedRunId.make(0) },
      ],
      destination: SortedRunId.make(0),
      isBottom: true,
    };
    const overlapping: CompactionJob = {
      sources: [
        { _tag: "SortedRun", id: SortedRunId.make(2) },
        { _tag: "SortedRun", id: SortedRunId.make(1) },
      ],
      destination: SortedRunId.make(1),
      isBottom: false,
    };
    const merged = Result.getOrThrow(commit(start, start, "overlapping", overlapping, 201));
    expect(runIds(merged)).toEqual([1, 0]);
    const late = commit(merged, start, "zombie", zombie, 999);
    expect(Result.isFailure(late) && late.failure._tag).toBe("CompactionInputsChangedError");
    // The same commit is accepted while its runs still hold what it merged.
    const onTime = Result.getOrThrow(commit(start, start, "zombie", zombie, 999));
    expect(
      onTime.sortedRuns.map((sortedRun) => [sortedRun.id, sortedRun.ssts.map((h) => h.id)]),
    ).toEqual([
      [2, [ulid(102)]],
      [0, [ulid(999)]],
    ]);
  });
});
