/**
 * Reads everystate's `-json` result and turns it into a formal check's outcome: `pass`, the name of
 * the violated property, or why the run gave neither.
 */

/** What everystate's `-json` flag prints: one result object, the last line of its output. */
export interface EverystateResult {
  /** `ok`, `invariant`, `invariant-init`, `action-property`, `liveness`, `deadlock`, ... */
  readonly status: string;
  /** The violated property, when everystate can name it (not for every temporal property). */
  readonly name: string | undefined;
  /** Why a run could not start or finish (`setup-error`, `error`). */
  readonly message: string | undefined;
  readonly distinct: number | undefined;
}

const optionalString = (value: unknown): string | undefined =>
  typeof value === "string" ? value : undefined;

/** Parses the last line of everystate's output, or `undefined` when it is not a result object. */
export const parseEverystateResult = (stdout: string): EverystateResult | undefined => {
  const last = stdout.trim().split("\n").at(-1);
  if (last === undefined || !last.startsWith("{")) return undefined;
  let parsed: unknown;
  try {
    parsed = JSON.parse(last);
  } catch {
    return undefined;
  }
  if (typeof parsed !== "object" || parsed === null) return undefined;
  const status = optionalString("status" in parsed ? parsed.status : undefined);
  if (status === undefined) return undefined;
  const distinct = "distinct" in parsed ? parsed.distinct : undefined;
  return {
    status,
    name: optionalString("name" in parsed ? parsed.name : undefined),
    message: optionalString("message" in parsed ? parsed.message : undefined),
    distinct: typeof distinct === "number" ? distinct : undefined,
  };
};

/** The config's only temporal property, when its `PROPERTIES` section names exactly one. */
export const singleProperty = (config: string): string | undefined => {
  const lines = config.split("\n").map((line) => line.trim());
  const start = lines.findIndex((line) => line === "PROPERTIES" || line === "PROPERTY");
  if (start < 0) return undefined;
  const names: Array<string> = [];
  for (const line of lines.slice(start + 1)) {
    if (line === "") continue;
    if (/^[A-Z_]+(\s|$)/.test(line)) break;
    names.push(...line.split(/\s+/));
  }
  return names.length === 1 ? names[0] : undefined;
};

/**
 * The outcome a run's result stands for: `pass`, the violated property's name, or a description
 * of why the run gave neither. A temporal property everystate does not name (one quantified over
 * a leads-to, as TLC does not name it either) is the config's only one (D110).
 */
export const actualOutcome = (result: EverystateResult | undefined, config: string): string => {
  if (result === undefined) return "no result from everystate";
  switch (result.status) {
    case "ok":
      return "pass";
    case "invariant":
    case "invariant-init":
    case "action-property":
      return result.name ?? `${result.status} with no name`;
    case "liveness":
      return result.name ?? singleProperty(config) ?? "a temporal property with no name";
    default:
      return `everystate ${result.status}${result.message === undefined ? "" : `: ${result.message}`}`;
  }
};
