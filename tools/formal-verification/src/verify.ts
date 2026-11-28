/**
 * Runs every formal check with everystate and compares each run to its expected outcome.
 *
 * Usage: `node tools/formal-verification/src/verify.ts [check-name ...] [--json]`
 * (`vp run verify` runs all of them).
 *
 * everystate is a TLA+ model checker with TLC's semantics and state counts, in one native binary
 * that the `everystate` package ships (pinned in the workspace catalog, D139). No Java is needed.
 * Set `EVERYSTATE_BINARY` to use another build, and `EVERYSTATE_WORKERS` to change the number of
 * search threads (default `auto`, one per core; the result is the same with any number). Every run
 * has a hard time limit, so an oversized bound fails fast instead of hanging.
 */
import { spawn } from "node:child_process";
import {
  copyFileSync,
  existsSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { actualOutcome, parseEverystateResult } from "./everystate-result.ts";
import { FORMAL_CHECKS, type FormalCheck, type FormalCheckRun } from "./formal-checks.ts";

const SPECS = resolve(import.meta.dirname, "..", "specs");

/**
 * The native everystate binary for this platform. The package's `bin` is a Node launcher that
 * runs it as a child process; killing the launcher at a time limit would leave the checker running,
 * so the runner spawns the binary itself.
 */
const resolveEverystate = (): string => {
  const override = process.env["EVERYSTATE_BINARY"];
  if (override !== undefined) return override;
  // The package exports only its WebAssembly module (`wasm/everystate.mjs`); the native binaries
  // sit beside it, under `native/<platform>-<arch>/`.
  const packageRoot = dirname(dirname(fileURLToPath(import.meta.resolve("everystate"))));
  const executable = process.platform === "win32" ? "everystate.exe" : "everystate";
  const binary = join(packageRoot, "native", `${process.platform}-${process.arch}`, executable);
  if (!existsSync(binary)) {
    throw new Error(
      `everystate ships no binary for ${process.platform}-${process.arch}. Build it (cargo install everystate) and set EVERYSTATE_BINARY to its path.`,
    );
  }
  return binary;
};

/** Outcome of one everystate run. */
interface RunOutcome {
  readonly check: string;
  readonly config: string;
  readonly broken: string;
  readonly expected: string;
  readonly actual: string;
  readonly ok: boolean;
  readonly distinctStates: number | null;
  readonly seconds: number;
}

const runEverystate = (
  binary: string,
  check: FormalCheck,
  run: FormalCheckRun,
): Promise<RunOutcome> =>
  new Promise((done) => {
    const work = mkdtempSync(join(tmpdir(), `everystate-${check.name}-`));
    copyFileSync(join(SPECS, check.spec), join(work, check.spec));
    const config = readFileSync(join(SPECS, run.config), "utf8").replace(
      /Broken = "[^"]*"/,
      `Broken = "${run.broken}"`,
    );
    writeFileSync(join(work, "run.cfg"), config);
    const started = Date.now();
    const workers = process.env["EVERYSTATE_WORKERS"] ?? "auto";
    const child = spawn(binary, ["-workers", workers, "-json", "-config", "run.cfg", check.spec], {
      cwd: work,
    });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (chunk: Buffer) => (stdout += chunk.toString()));
    child.stderr.on("data", (chunk: Buffer) => (stderr += chunk.toString()));
    let timedOut = false;
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill("SIGKILL");
    }, run.timeLimitSeconds * 1000);
    child.on("close", () => {
      clearTimeout(timer);
      const result = parseEverystateResult(stdout);
      const actual = timedOut
        ? `timed out after ${run.timeLimitSeconds}s`
        : actualOutcome(result, config);
      if (actual === run.expect) rmSync(work, { recursive: true, force: true });
      else writeFileSync(join(work, "everystate.out"), `${stdout}${stderr}`);
      done({
        check: check.name,
        config: run.config,
        broken: run.broken,
        expected: run.expect,
        actual,
        ok: actual === run.expect,
        distinctStates: result?.distinct ?? null,
        seconds: Math.round((Date.now() - started) / 100) / 10,
      });
    });
  });

const main = async () => {
  const args = process.argv.slice(2);
  const json = args.includes("--json");
  const names = args.filter((arg) => !arg.startsWith("--"));
  const checks = FORMAL_CHECKS.filter((check) => names.length === 0 || names.includes(check.name));
  const binary = resolveEverystate();
  const outcomes: Array<RunOutcome> = [];
  for (const check of checks) {
    for (const run of check.runs) {
      const outcome = await runEverystate(binary, check, run);
      outcomes.push(outcome);
      if (!json) {
        console.log(
          `${outcome.ok ? "✓" : "✗"} ${check.name} ${run.config} Broken=${run.broken}: expected ${run.expect}, got ${outcome.actual}` +
            `${outcome.distinctStates === null ? "" : ` (${outcome.distinctStates} states)`} in ${outcome.seconds}s`,
        );
      }
    }
  }
  if (json) console.log(JSON.stringify(outcomes, null, 2));
  const failed = outcomes.filter((outcome) => !outcome.ok);
  if (failed.length > 0) {
    console.error(
      `${failed.length} formal check run(s) did not have the expected outcome. Each one's spec, run.cfg, and everystate.out are kept in an everystate-<check>-* temp directory; rerun there with \`everystate -config run.cfg <Spec>.tla\` for TLC-style output and the trace.`,
    );
    process.exit(1);
  }
};

await main();
