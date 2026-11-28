import { spawnSync } from "node:child_process";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { describe, expect, it } from "vite-plus/test";

import { actualOutcome, parseEverystateResult, singleProperty } from "./everystate-result.ts";

const binary = join(
  dirname(dirname(fileURLToPath(import.meta.resolve("everystate")))),
  "native",
  `${process.platform}-${process.arch}`,
  process.platform === "win32" ? "everystate.exe" : "everystate",
);

/** A counter that stops at 3, with one property of each kind a formal check names. */
const COUNTER = `---- MODULE Counter ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 3 /\\ n' = n + 1
Spec == Init /\\ [][Next]_n /\\ WF_n(Next)
Small == n < 2
Grows == [][n' > n]_n
Shrinks == [][n' < n]_n
ReachesFive == <>(n = 5)
EveryStepFinishes == \\A k \\in 1..2 : (n = k) ~> (n = 5)
====
`;

/** Runs the real checker on `COUNTER` with `config`, as `verify.ts` does, and maps its result. */
const outcomeOf = (config: string) => {
  const work = mkdtempSync(join(tmpdir(), "everystate-result-"));
  writeFileSync(join(work, "Counter.tla"), COUNTER);
  writeFileSync(join(work, "run.cfg"), config);
  const run = spawnSync(binary, ["-json", "-config", "run.cfg", "Counter.tla"], {
    cwd: work,
    encoding: "utf8",
  });
  return actualOutcome(parseEverystateResult(run.stdout), config);
};

describe("everystate's result as a formal check's outcome (D139)", () => {
  it("is pass when every reachable state was checked and nothing broke", () => {
    expect(outcomeOf("SPECIFICATION Spec\nPROPERTY Grows\nCHECK_DEADLOCK FALSE\n")).toBe("pass");
  });

  it("names a violated invariant and a violated action property", () => {
    expect(outcomeOf("SPECIFICATION Spec\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n")).toBe("Small");
    expect(outcomeOf("SPECIFICATION Spec\nPROPERTY Shrinks\nCHECK_DEADLOCK FALSE\n")).toBe(
      "Shrinks",
    );
  });

  it("names a violated temporal property, and falls back to the config's only one when everystate cannot", () => {
    expect(outcomeOf("SPECIFICATION Spec\nPROPERTY ReachesFive\nCHECK_DEADLOCK FALSE\n")).toBe(
      "ReachesFive",
    );
    // A leads-to under a quantifier comes back without a name, as it does from TLC (D110).
    expect(
      outcomeOf("SPECIFICATION Spec\nPROPERTIES\n  EveryStepFinishes\nCHECK_DEADLOCK FALSE\n"),
    ).toBe("EveryStepFinishes");
  });

  it("reports a deadlock, an unknown property, and a spec that does not parse as neither pass nor a property", () => {
    expect(outcomeOf("SPECIFICATION Spec\n")).toBe("everystate deadlock");
    expect(outcomeOf("SPECIFICATION Spec\nINVARIANT Missing\n")).toMatch(
      /^everystate setup-error: The invariant Missing/,
    );
  });

  it("reads only a JSON object on the last line of the output", () => {
    expect(parseEverystateResult("")).toBeUndefined();
    expect(parseEverystateResult("Error: something\n")).toBeUndefined();
    expect(parseEverystateResult('{"status":')).toBeUndefined();
    expect(parseEverystateResult('{"name":"X"}')).toBeUndefined();
    expect(parseEverystateResult('noise\n{"status":"ok","distinct":7}\n')).toEqual({
      status: "ok",
      name: undefined,
      message: undefined,
      distinct: 7,
    });
    expect(actualOutcome(undefined, "")).toBe("no result from everystate");
  });

  it("finds the config's only temporal property, and none when it lists several", () => {
    expect(singleProperty("SPECIFICATION Spec\nPROPERTIES\n  Drains\nCHECK_DEADLOCK FALSE\n")).toBe(
      "Drains",
    );
    expect(singleProperty("SPECIFICATION Spec\nPROPERTIES\n  Drains\n  Settles\n")).toBeUndefined();
    expect(singleProperty("SPECIFICATION Spec\nINVARIANT TypeOK\n")).toBeUndefined();
  });
});
